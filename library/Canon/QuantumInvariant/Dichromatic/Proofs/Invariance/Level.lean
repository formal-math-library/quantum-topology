/-
The level of a node as an oriented three-manifold.
-/
import Canon.Lemmas.Manifold.RegularLevelTube.Orientation
import Canon.Lemmas.Manifold.RegularLevelTube.Tube
import Canon.QuantumInvariant.Dichromatic.Proofs.Invariance.LevelCopy

/-!
# The level of a node

The level of a regular node of an oriented compact four-manifold is a closed three-manifold,
oriented as the boundary of the lower side.  Two copies of it differ by an orientation preserving
diffeomorphism, maps into the level lift smoothly to a copy, and so do the framed circles of the
tubes.

## Main results

* `HandleCalculus.exists_isLevelCopy`: every regular node has a copy of its level.
* `HandleCalculus.IsLevelCopy.exists_lift`: smooth maps into the level lift to every copy.
* `HandleCalculus.IsLevelCopy.exists_diffeomorph`: any two copies are diffeomorphic, oriented.
* `HandleCalculus.IsLevelCopy.exists_bands`: the framed circles of the tubes lie in the copy.
-/

noncomputable section

open Set Function Module
open scoped Manifold ContDiff Topology
open Canon (ClosedOrientedManifold)

namespace HandleCalculus

/-- Two bases with the same vectors except the first, whose first vectors have positive values
under a functional that vanishes on the others, have one orientation. -/
theorem orientation_eq_of_forall_ne {V ι : Type*} [AddCommGroup V] [Module ℝ V] [Fintype ι]
    [DecidableEq ι] (c c' : Basis ι ℝ V) (i : ι) (ℓ : V →ₗ[ℝ] ℝ) (h : ∀ k, k ≠ i → c' k = c k)
    (hℓ : ∀ k, k ≠ i → ℓ (c k) = 0) (hc : 0 < ℓ (c i)) (hc' : 0 < ℓ (c' i)) :
    c.orientation = c'.orientation := by
  have hdet : c.det c' = c.repr (c' i) i := by
    have hu : (c' : ι → V) = Function.update c i (∑ k, c.repr (c' i) k • c k) := by
      funext k
      rcases eq_or_ne k i with rfl | hk
      · rw [Function.update_self, c.sum_repr]
      · rw [Function.update_of_ne hk, h k hk]
    rw [hu, AlternatingMap.map_update_sum]
    rw [Finset.sum_eq_single i]
    · rw [AlternatingMap.map_update_smul, Function.update_eq_self, c.det_self,
        Function.update_self, c.sum_repr, smul_eq_mul, mul_one]
    · intro k _ hk
      rw [AlternatingMap.map_update_smul, AlternatingMap.map_update_self _ _ hk.symm, smul_zero]
    · simp
  have hrepr : ℓ (c' i) = c.repr (c' i) i * ℓ (c i) := by
    conv_lhs => rw [← c.sum_repr (c' i), map_sum]
    rw [Finset.sum_eq_single i (fun k _ hk => by simp [hℓ k hk]) (by simp)]
    simp
  rw [Basis.orientation_eq_iff_det_pos, hdet]
  exact pos_of_mul_pos_left (hrepr ▸ hc') hc.le

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M]

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

private abbrev E4 := EuclideanSpace ℝ (Fin 4)

omit [IsManifold (𝓡 4) ∞ M] in
/-- A regular node cuts out its level as a regular zero set. -/
theorem isRegularZeroSet_cut {N : Cerf.Node M} (hN : N.IsRegular) :
    Manifold.IsRegularZeroSet (𝓡 4) 3 fun _ : Fin 1 => N.cut where
  contMDiff _ := hN.contMDiff_cut
  isInteriorPoint _ _ := BoundarylessManifold.isInteriorPoint
  finrank_eq := finrank_euclideanSpace_fin
  surjective x hx w := by
    let D : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ := mfderiv (𝓡 4) 𝓘(ℝ, ℝ) N.cut x
    have hne : D.toLinearMap ≠ 0 := fun h0 =>
      hN.mfderiv_ne_zero x (hx 0) (ContinuousLinearMap.ext fun v => LinearMap.congr_fun h0 v)
    obtain ⟨v, hv⟩ := LinearMap.surjective_of_ne_zero hne (w 0)
    exact ⟨v, fun l => hv.trans (congrArg w (Subsingleton.elim 0 l))⟩

/-- A regular node with compact values up to one of the cut has a copy of its level, oriented as
the boundary of the lower side. -/
theorem exists_isLevelCopy_of_isCompact [T2Space M] [SigmaCompactSpace M]
    {N : Cerf.Node M} (hN : N.IsRegular) (hK : IsCompact {x | |N.cut x| ≤ 1})
    (o : Manifold.Orientation (𝓡 4) M) :
    ∃ (Y : ClosedOrientedManifold 3) (j : Y.carrier → M), IsLevelCopy N o Y j := by
  set F : Fin 1 → M → ℝ := fun _ => N.cut
  have h := isRegularZeroSet_cut hN
  let _ := h.chartedSpace
  have := h.isManifold
  have : CompactSpace (Manifold.zeroSet F) := isCompact_iff_compactSpace.1
    (hK.of_isClosed_subset h.isClosed fun x hx => show |N.cut x| ≤ 1 by
      rw [show N.cut x = 0 from hx 0, abs_zero]
      exact zero_le_one)
  have : LocallyConnectedSpace (Manifold.zeroSet F) :=
    ChartedSpace.locallyConnectedSpace E3 _
  obtain ⟨δ, T, hδ, -, hT, hT0, hTl, -, -, hfT⟩ := h.exists_tube one_pos
    (hK.of_isClosed_subset (by
        simp only [ofPred_forall]
        exact isClosed_iInter fun _ =>
          isClosed_le hN.contMDiff_cut.continuous.abs continuous_const) fun x hx => hx 0)
    fun x _ => BoundarylessManifold.isInteriorPoint
  let b₁ : Basis (Fin 1) ℝ (Fin 1 → ℝ) := Pi.basisFun ℝ (Fin 1)
  have h1 : 1 = finrank ℝ (Fin 1 → ℝ) := by simp
  let w₁ : Manifold.Orientation 𝓘(ℝ, Fin 1 → ℝ) (Fin 1 → ℝ) :=
    Manifold.Orientation.ofModel _ (b₁.reindex (finCongr h1)).orientation
  obtain ⟨R, hR⟩ := Manifold.Orientation.exists_preservesAt_cube_prod o w₁ hδ hTl
  refine ⟨{ carrier := Manifold.zeroSet F, orientation := R.toOther }, Subtype.val,
    h.contMDiff_val, Topology.IsEmbedding.subtypeVal, ?_, ?_⟩
  · exact Subtype.range_coe.trans (Set.ext fun x => ⟨fun hx => hx 0, fun hx _ => hx⟩)
  have hz : ∀ (y : Manifold.zeroSet F) (l : Fin 1), |((0 : Fin 1 → ℝ), y).1 l| < δ := fun y l => by
    simpa using hδ
  have hTd : ∀ q, MDifferentiableAt (𝓘(ℝ, Fin 1 → ℝ).prod (𝓡 3)) (𝓡 4) T q := fun q =>
    (hT q).mdifferentiableAt (by simp)
  -- the differential of the copy and of the cut along the tube
  have hincl : ∀ (y : Manifold.zeroSet F) (a : E3),
      mfderiv (𝓡 3) (𝓡 4) Subtype.val y a =
        mfderiv (𝓘(ℝ, Fin 1 → ℝ).prod (𝓡 3)) (𝓡 4) T ((0 : Fin 1 → ℝ), y) (0, a) := by
    intro y a
    have hc := mfderiv_comp (I' := 𝓘(ℝ, Fin 1 → ℝ).prod (𝓡 3)) y (hTd ((0 : Fin 1 → ℝ), y))
      (mdifferentiableAt_const.prodMk mdifferentiableAt_id :
        MDifferentiableAt (𝓡 3) (𝓘(ℝ, Fin 1 → ℝ).prod (𝓡 3))
          (fun z : Manifold.zeroSet F => ((0 : Fin 1 → ℝ), z)) y)
    rw [show (T ∘ fun z : Manifold.zeroSet F => ((0 : Fin 1 → ℝ), z)) = Subtype.val from
      funext hT0, mfderiv_prod_right] at hc
    rw [hc]
    rfl
  have hcut : ∀ (y : Manifold.zeroSet F) (p : (Fin 1 → ℝ) × E3),
      mfderiv (𝓡 4) 𝓘(ℝ, ℝ) N.cut y.1
        (mfderiv (𝓘(ℝ, Fin 1 → ℝ).prod (𝓡 3)) (𝓡 4) T ((0 : Fin 1 → ℝ), y) p) = p.1 0 := by
    intro y p
    have h1 := mfderiv_comp (I' := 𝓡 4) ((0 : Fin 1 → ℝ), y)
      (hN.contMDiff_cut.mdifferentiableAt (by simp) (x := T ((0 : Fin 1 → ℝ), y)))
      (hTd ((0 : Fin 1 → ℝ), y))
    have hev : ∀ᶠ q in 𝓝 ((0 : Fin 1 → ℝ), y), (N.cut ∘ T) q = q.1 0 := by
      filter_upwards [Filter.eventually_all.2 fun l => ((continuous_apply l).comp
        continuous_fst).abs.continuousAt.eventually_lt continuousAt_const (hz y l)] with q hq
      exact hfT q hq 0
    have h2 : HasMFDerivAt (𝓘(ℝ, Fin 1 → ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ)
        (fun q : (Fin 1 → ℝ) × Manifold.zeroSet F => q.1 0) ((0 : Fin 1 → ℝ), y)
        ((ContinuousLinearMap.proj 0).comp
          (ContinuousLinearMap.fst ℝ (Fin 1 → ℝ) E3)) :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℝ) 0).hasMFDerivAt.comp _
        (hasMFDerivAt_fst _)
    have h4 := DFunLike.congr_fun (h1.symm.trans (h2.congr_of_eventuallyEq hev).mfderiv) p
    rw [hT0 y] at h4
    exact h4
  have hinj : ∀ y : Manifold.zeroSet F, Injective (mfderiv (𝓡 3) (𝓡 4) Subtype.val y) :=
    fun y a a' e => congrArg Prod.snd (((hTl _ (hz y)).bijective_mfderiv (by simp)).1
      ((hincl y a).symm.trans (e.trans (hincl y a'))))
  have hrk : finrank ℝ E3 + 1 = finrank ℝ E4 := by simp
  refine ⟨hinj, hrk, fun y b c hc0 hcs => ?_⟩
  obtain ⟨A, hA, hAo⟩ := hR ((0 : Fin 1 → ℝ), y) (hz y)
  rw [hT0 y] at hA hAo
  -- everything is read in the model spaces
  let A' : ((Fin 1 → ℝ) × E3) ≃ₗ[ℝ] E4 := A
  let b' : Basis (Fin (finrank ℝ E3)) ℝ E3 := b
  let c' : Basis (Fin (finrank ℝ E4)) ℝ E4 := c
  let Dj : E3 →L[ℝ] E4 := mfderiv (𝓡 3) (𝓡 4) Subtype.val y
  let DT : ((Fin 1 → ℝ) × E3) →L[ℝ] E4 :=
    mfderiv (𝓘(ℝ, Fin 1 → ℝ).prod (𝓡 3)) (𝓡 4) T ((0 : Fin 1 → ℝ), y)
  let Dh : E4 →L[ℝ] ℝ := mfderiv (𝓡 4) 𝓘(ℝ, ℝ) N.cut y.1
  have hA' : ∀ p, A' p = DT p := hA
  have hDj : ∀ a, Dj a = DT (0, a) := hincl y
  have hDh : ∀ p, Dh (DT p) = p.1 0 := hcut y
  let e₁ : Basis (Fin (finrank ℝ (Fin 1 → ℝ))) ℝ (Fin 1 → ℝ) := b₁.reindex (finCongr h1)
  let c₁ : Basis (Fin (finrank ℝ E4)) ℝ E4 :=
    (((e₁.prod b').reindex (_root_.Orientation.finSumFinrankEquiv ℝ (Fin 1 → ℝ) E3)).map
      A').reindex (finCongr A'.finrank_eq)
  have hpre : ∀ (k : Fin (finrank ℝ E4)) (s : Fin (finrank ℝ (Fin 1 → ℝ)) ⊕ Fin (finrank ℝ E3)),
      (_root_.Orientation.finSumFinrankEquiv ℝ (Fin 1 → ℝ) E3 s : ℕ) = (k : ℕ) →
        c₁ k = A' ((e₁.prod b') s) := fun k s hs => by
    have hk : (_root_.Orientation.finSumFinrankEquiv ℝ (Fin 1 → ℝ) E3).symm
        ((finCongr A'.finrank_eq).symm k) = s := (Equiv.symm_apply_eq _).2 (Fin.ext hs.symm)
    simp only [c₁, Basis.reindex_apply, Basis.map_apply, hk]
  have hfr : finrank ℝ (Fin 1 → ℝ) = 1 := h1.symm
  have hc₁0 : c₁ (Fin.cast hrk 0) = DT ((fun _ => 1), 0) := by
    rw [hpre _ (Sum.inl ⟨0, by omega⟩) (by simp [_root_.Orientation.finSumFinrankEquiv]), hA']
    refine congrArg DT (Prod.ext (funext fun l => ?_) (by simp))
    simp [e₁, b₁, Pi.basisFun_apply, Subsingleton.elim l 0]
  have hc₁s : ∀ i : Fin (finrank ℝ E3), c₁ (Fin.cast hrk i.succ) = Dj (b' i) := fun i => by
    rw [hpre _ (Sum.inr i) (by simp [_root_.Orientation.finSumFinrankEquiv, hfr]; omega), hA',
      hDj]
    refine congrArg DT (Prod.ext (by simp) ?_)
    simp
  have hne : ∀ k, k ≠ Fin.cast hrk 0 → ∃ i, k = Fin.cast hrk (Fin.succ i) := fun k hk => by
    have hk0 : k.val ≠ 0 := fun e => hk (Fin.ext e)
    have hk4 := k.2
    refine ⟨⟨k.val - 1, by omega⟩, Fin.ext ?_⟩
    simp
    omega
  have key : c₁.orientation = c'.orientation := by
    refine orientation_eq_of_forall_ne c₁ c' (Fin.cast hrk 0) Dh.toLinearMap ?_ ?_ ?_ hc0
    · intro k hk
      obtain ⟨i, rfl⟩ := hne k hk
      exact (hcs i).trans (hc₁s i).symm
    · intro k hk
      obtain ⟨i, rfl⟩ := hne k hk
      exact (congrArg Dh ((hc₁s i).trans (hDj _))).trans (hDh _)
    · exact lt_of_lt_of_eq one_pos ((congrArg Dh hc₁0).trans (hDh _)).symm
  let ro : _root_.Orientation ℝ E3 (Fin (finrank ℝ E3)) := R.toFun y
  let oy : _root_.Orientation ℝ E4 (Fin (finrank ℝ E4)) := o.toFun y.1
  have hmap : c₁.orientation = _root_.Orientation.reindex ℝ E4 (finCongr A'.finrank_eq)
      (_root_.Orientation.map _ A' (_root_.Orientation.prod e₁.orientation b'.orientation)) := by
    rw [_root_.Orientation.prod_basis_orientation, ← Basis.orientation_map,
      ← Basis.orientation_reindex]
  have hAo' : _root_.Orientation.reindex ℝ E4 (finCongr A'.finrank_eq)
      (_root_.Orientation.map _ A' (_root_.Orientation.prod e₁.orientation ro)) = oy := hAo
  show b'.orientation = ro ↔ c'.orientation = oy
  rw [← key, hmap]
  constructor
  · intro hb
    rw [hb, hAo']
  · intro hc
    rcases _root_.Orientation.eq_or_eq_neg b'.orientation ro (Fintype.card_fin _) with hb | hb
    · exact hb
    · rw [hb, _root_.Orientation.prod_neg_right, _root_.Orientation.map_neg,
        _root_.Orientation.reindex_neg, hAo'] at hc
      exact absurd hc.symm (Module.Ray.ne_neg_self _)

/-- Every regular node has a copy of its level, oriented as the boundary of the lower side. -/
theorem exists_isLevelCopy [T2Space M] [CompactSpace M] {N : Cerf.Node M} (hN : N.IsRegular)
    (o : Manifold.Orientation (𝓡 4) M) :
    ∃ (Y : ClosedOrientedManifold 3) (j : Y.carrier → M), IsLevelCopy N o Y j :=
  exists_isLevelCopy_of_isCompact hN
    (isClosed_le (continuous_abs.comp hN.contMDiff_cut.continuous) continuous_const).isCompact o

/-- The level structures of all copies agree: two copies differ by a diffeomorphism. -/
theorem IsLevelCopy.exists_diffeomorph_zeroSet {N : Cerf.Node M} (hN : N.IsRegular)
    {o : Manifold.Orientation (𝓡 4) M} {Y : ClosedOrientedManifold 3} {j : Y.carrier → M}
    (h : IsLevelCopy N o Y j) :
    letI := (isRegularZeroSet_cut hN).chartedSpace
    ∃ g : Y.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ Manifold.zeroSet (fun _ : Fin 1 => N.cut),
      ∀ y, (g y : M) = j y := by
  have hr := isRegularZeroSet_cut hN
  let _ := hr.chartedSpace
  have := hr.isManifold
  have hmem : ∀ y, j y ∈ Manifold.zeroSet fun _ : Fin 1 => N.cut := fun y _ =>
    (h.2.2.1 ▸ mem_range_self y : j y ∈ N.level)
  let g : Y.carrier → Manifold.zeroSet (fun _ : Fin 1 => N.cut) := fun y => ⟨j y, hmem y⟩
  have hg : ContMDiff (𝓡 3) (𝓡 3) ∞ g :=
    contMDiffOn_univ.1 (hr.contMDiffOn_of_comp_val h.1.contMDiffOn)
  have hbij : ∀ y, Bijective (mfderiv (𝓡 3) (𝓡 3) g y) := fun y => by
    have hinj : Injective (mfderiv (𝓡 3) (𝓡 3) g y) := fun a b e => by
      refine h.2.2.2.1 y ?_
      have hc := mfderiv_comp y (hr.contMDiff_val.mdifferentiableAt (by simp) (x := g y))
        (hg.mdifferentiableAt (by simp))
      rw [show (Subtype.val ∘ g) = j from rfl] at hc
      rw [hc]
      exact congrArg (mfderiv (𝓡 3) (𝓡 4) Subtype.val (g y)) e
    let D : E3 →L[ℝ] E3 := mfderiv (𝓡 3) (𝓡 3) g y
    exact ⟨hinj, (LinearMap.injective_iff_surjective (f := D.toLinearMap)).1 hinj⟩
  have hgl : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ g := fun y =>
    Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
      BoundarylessManifold.isInteriorPoint (Filter.Eventually.of_forall fun z => hg z) (hbij y)
  refine ⟨hgl.diffeomorphOfBijective ⟨fun a b e => h.2.1.injective (congrArg Subtype.val e),
    fun x => ?_⟩, fun y => rfl⟩
  have hx : x.1 ∈ N.level := x.2 0
  obtain ⟨y, hy⟩ : x.1 ∈ range j := h.2.2.1.symm ▸ hx
  exact ⟨y, Subtype.ext hy⟩

/-- A smooth map into the level lifts smoothly to every copy. -/
theorem IsLevelCopy.exists_lift {N : Cerf.Node M} (hN : N.IsRegular)
    {o : Manifold.Orientation (𝓡 4) M} {Y : ClosedOrientedManifold 3} {j : Y.carrier → M}
    (h : IsLevelCopy N o Y j) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
    [TopologicalSpace H] {J : ModelWithCorners ℝ E H} {P : Type*} [TopologicalSpace P]
    [ChartedSpace H P] {g : P → M} (hg : ContMDiff J (𝓡 4) ∞ g) (hmem : ∀ p, g p ∈ N.level) :
    ∃ g' : P → Y.carrier, ContMDiff J (𝓡 3) ∞ g' ∧ ∀ p, j (g' p) = g p := by
  have hr := isRegularZeroSet_cut hN
  let _ := hr.chartedSpace
  have := hr.isManifold
  obtain ⟨G, hG⟩ := h.exists_diffeomorph_zeroSet hN
  let g₀ : P → Manifold.zeroSet (fun _ : Fin 1 => N.cut) := fun p => ⟨g p, fun _ => hmem p⟩
  have hg₀ : ContMDiff J (𝓡 3) ∞ g₀ := contMDiffOn_univ.1 (hr.contMDiffOn_of_comp_val
    hg.contMDiffOn)
  refine ⟨G.symm ∘ g₀, G.symm.contMDiff.comp hg₀, fun p => ?_⟩
  show j (G.symm (g₀ p)) = g p
  rw [← hG, G.apply_symm_apply]

/-- Two copies of a level differ by an orientation preserving diffeomorphism. -/
theorem IsLevelCopy.exists_diffeomorph {N : Cerf.Node M} (hN : N.IsRegular)
    {o : Manifold.Orientation (𝓡 4) M} {Y Y' : ClosedOrientedManifold 3} {j : Y.carrier → M}
    {j' : Y'.carrier → M} (h : IsLevelCopy N o Y j) (h' : IsLevelCopy N o Y' j') :
    ∃ φ : Y.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ Y'.carrier, (∀ y, j' (φ y) = j y) ∧
      (Manifold.Orientation.ofOther Y.orientation).Preserves
        (Manifold.Orientation.ofOther Y'.orientation) φ := by
  let _ := (isRegularZeroSet_cut hN).chartedSpace
  have := (isRegularZeroSet_cut hN).isManifold
  obtain ⟨G, hG⟩ := h.exists_diffeomorph_zeroSet hN
  obtain ⟨G', hG'⟩ := h'.exists_diffeomorph_zeroSet hN
  have hφ : ∀ y, j' ((G.trans G'.symm) y) = j y := fun y => by
    show j' (G'.symm (G y)) = j y
    rw [← hG', G'.apply_symm_apply, hG]
  refine ⟨G.trans G'.symm, hφ, fun y => ?_⟩
  set φ := G.trans G'.symm
  let A : E3 ≃ₗ[ℝ] E3 := (φ.mfderivToContinuousLinearEquiv (by simp) y).toLinearEquiv
  refine ⟨A, fun v => rfl, ?_⟩
  obtain ⟨hrk, hor⟩ := h.2.2.2.2
  obtain ⟨hrk', hor'⟩ := h'.2.2.2.2
  have : Nonempty (Fin (finrank ℝ E3)) := ⟨⟨0, by simp⟩⟩
  let ro : _root_.Orientation ℝ E3 (Fin (finrank ℝ E3)) :=
    (Manifold.Orientation.ofOther Y.orientation).toFun y
  let b : Basis (Fin (finrank ℝ E3)) ℝ E3 := (finBasis ℝ E3).adjustToOrientation ro
  have hb : b.orientation = ro := Basis.orientation_adjustToOrientation _ _
  let Dj : E3 →L[ℝ] E4 := mfderiv (𝓡 3) (𝓡 4) j y
  let Dj' : E3 →L[ℝ] E4 := mfderiv (𝓡 3) (𝓡 4) j' (φ y)
  let Dh : E4 →L[ℝ] ℝ := mfderiv (𝓡 4) 𝓘(ℝ, ℝ) N.cut (j y)
  have hd : ∀ v, Dj' (A v) = Dj v := fun v => by
    have hc := mfderiv_comp y (h'.1.mdifferentiableAt (by simp) (x := φ y))
      (φ.contMDiff.mdifferentiableAt (by simp))
    rw [show (j' ∘ φ) = j from funext hφ] at hc
    show _ = mfderiv (𝓡 3) (𝓡 4) j y v
    rw [hc]
    rfl
  -- a frame of the four-manifold that starts upwards
  have hy : j y ∈ N.level := h.2.2.1 ▸ mem_range_self y
  have hDh0 : Dh ≠ 0 := hN.mfderiv_ne_zero (j y) hy
  obtain ⟨v, hv⟩ := LinearMap.surjective_of_ne_zero (f := Dh.toLinearMap) (fun h0 =>
    hDh0 (ContinuousLinearMap.ext fun v => LinearMap.congr_fun h0 v)) 1
  have hv' : Dh v = 1 := hv
  have hlevel : ∀ a, Dh (Dj a) = 0 := fun a => by
    have hc := mfderiv_comp y (hN.contMDiff_cut.mdifferentiableAt (by simp) (x := j y))
      (h.1.mdifferentiableAt (by simp))
    have h0 : N.cut ∘ j = fun _ => (0 : ℝ) :=
      funext fun z => (h.2.2.1 ▸ mem_range_self z : j z ∈ N.level)
    rw [h0, mfderiv_const] at hc
    exact (congrArg (fun L : E3 →L[ℝ] ℝ => L a) hc).symm
  let w : Fin (finrank ℝ E3 + 1) → E4 := Fin.cons v fun i => Dj (b i)
  have hw : LinearIndependent ℝ w := by
    rw [linearIndependent_finCons]
    refine ⟨b.linearIndependent.map' Dj.toLinearMap (LinearMap.ker_eq_bot.2 (h.2.2.2.1 y)),
      fun hm => ?_⟩
    have hle : Submodule.span ℝ (range fun i => Dj (b i)) ≤ LinearMap.ker Dh.toLinearMap :=
      Submodule.span_le.2 (range_subset_iff.2 fun i => hlevel _)
    have h0 : Dh v = 0 := hle hm
    exact one_ne_zero (hv'.symm.trans h0)
  let c : Basis (Fin (finrank ℝ E4)) ℝ E4 :=
    (basisOfLinearIndependentOfCardEqFinrank hw (by simp)).reindex (finCongr hrk)
  have hc : ∀ k, c (Fin.cast hrk k) = w k := fun k => by simp [c, finCongr]
  have hc0 : 0 < Dh (c (Fin.cast hrk 0)) := by
    rw [hc, show w 0 = v from rfl, hv']
    exact one_pos
  have hcs : ∀ i : Fin (finrank ℝ E3), c (Fin.cast hrk i.succ) = Dj (b i) := fun i => hc i.succ
  have ho := (hor y b c hc0 hcs).1 hb
  have hb' := hor' (φ y) (b.map A)
  rw [hφ y] at hb'
  have hres := (hb' c hc0 fun i => (hcs i).trans (hd (b i)).symm).2 ho
  show _root_.Orientation.reindex ℝ E3 (finCongr A.finrank_eq)
    (_root_.Orientation.map _ A ro) = _
  rw [← hb, ← Basis.orientation_map, ← hres]
  rfl

/-- The framed circles of the tubes of a node lie in every copy of its level. -/
theorem IsLevelCopy.exists_bands {N : Cerf.Node M} (hN : N.IsRegular)
    {o : Manifold.Orientation (𝓡 4) M} {Y : ClosedOrientedManifold 3} {j : Y.carrier → M}
    (h : IsLevelCopy N o Y j) :
    ∃ (S : Fin N.count → ℝ × ℂ → Y.carrier) (T : Fin N.count → ℝ → TangentBundle (𝓡 3) Y.carrier),
      (∀ i, ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ (S i)) ∧
      (∀ i p, j (S i p) = N.tube i p) ∧
      ∀ i t, tangentMap (𝓡 3) (𝓡 4) j (T i t) = nodeBand N i t := by
  choose S hS hjS using fun i =>
    h.exists_lift hN (hN.isTubeSystem.contMDiff i) (hN.isTubeSystem.mem i)
  refine ⟨S, fun i t => ⟨S i (2 * Real.pi * t, 0),
    mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (S i) (2 * Real.pi * t, 0) ((0 : ℝ), (1 : ℂ))⟩,
    hS, hjS, fun i t => ?_⟩
  have e : N.tube i = j ∘ S i := (funext fun p => hjS i p).symm
  rw [nodeBand, e, mfderiv_comp (2 * Real.pi * t, (0 : ℂ)) (h.1.mdifferentiableAt (by simp))
    ((hS i).mdifferentiableAt (by simp))]
  rfl

end HandleCalculus

end
