/-
The boundary of the first model as the level of the cut along the first opened piece.
-/
import Canon.Lemmas.Manifold.Orientation.Pullback
import Canon.QuantumInvariant.Dichromatic.Proofs.Invariance.Level
import Canon.Trisection.Proofs.LevelConfiguration
import Canon.Trisection.Proofs.Node.LevelFunction

/-!
# The level configuration in the manifold

The opened map of the first model carries its boundary onto the level of a cut along the first
opened piece, and the thickened surface to the first axis of the tube.  With the orientation for
which the surface followed by the first axis is positive it is a level copy.

## Main results

* `HandleCalculus.orientation_eq_of_cons_neg`: the sign of a cyclic shift of four vectors.
* `HandleCalculus.IsPieceData.exists_levelCopy`: the boundary of the first model is a level copy.
-/

open Set Filter Metric Topology Function Module
open scoped Manifold ContDiff Real
open Canon (ClosedOrientedManifold)

noncomputable section

namespace HandleCalculus

/-- Four vectors of which the first is minus the last of another basis, followed by its others,
have the orientation of that basis. -/
theorem orientation_eq_of_cons_neg {V : Type*} [AddCommGroup V] [Module ℝ V] {n : ℕ} (hn : n = 4)
    (p c : Basis (Fin n) ℝ V) (h0 : c (Fin.cast hn.symm 0) = -p (Fin.cast hn.symm 3))
    (h : ∀ i : Fin 3, c (Fin.cast hn.symm i.succ) = p (Fin.cast hn.symm i.castSucc)) :
    c.orientation = p.orientation := by
  subst hn
  rw [eq_comm, Basis.orientation_eq_iff_det_pos, Basis.det_apply]
  have hm : p.toMatrix c = !![0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1; -1, 0, 0, 0] := by
    have c0 : c 0 = -p 3 := h0
    have c1 : c 1 = p 0 := h 0
    have c2 : c 2 = p 1 := h 1
    have c3 : c 3 = p 2 := h 2
    ext i j
    rw [Basis.toMatrix_apply]
    fin_cases i <;> fin_cases j <;> simp [c0, c1, c2, c3]
  rw [hm]
  simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]

/-- The thickening by the disc is the identity to first order at the centre. -/
theorem hasFDerivAt_shrink_zero {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    HasFDerivAt (shrink 1 : E → E) (ContinuousLinearMap.id ℝ E) 0 := by
  have hc : DifferentiableAt ℝ (fun w : E => (1 : ℝ) * (√(1 + ‖w‖ ^ 2))⁻¹) 0 :=
    ((((differentiableAt_const (1 : ℝ)).add (differentiableAt_id.norm_sq ℝ)).sqrt
      (by simp)).inv (by simp)).const_mul _
  refine (hc.hasFDerivAt.smul (hasFDerivAt_id (0 : E))).congr_fderiv ?_
  ext v
  simp

/-- The thickened axis in the tube has at the centre the axis as its differential. -/
theorem mfderiv_axis {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
    (x : S) (u : EuclideanSpace ℝ (Fin 2)) (a : EuclideanSpace ℝ (Fin 1)) :
    mfderiv ((𝓡 2).prod (𝓡 1)) ((𝓡 2).prod (𝓡 2))
      (Prod.map id fun w : EuclideanSpace ℝ (Fin 1) => horizontal (shrink 1 w)) (x, 0) (u, a) =
      (u, horizontal a) := by
  have hd : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 1) => horizontal (shrink 1 w)) horizontal
      0 :=
    (horizontal.hasFDerivAt.comp (0 : EuclideanSpace ℝ (Fin 1))
      hasFDerivAt_shrink_zero).congr_fderiv (by simp)
  rw [mfderiv_prodMap mdifferentiableAt_id hd.hasMFDerivAt.mdifferentiableAt,
    hd.hasMFDerivAt.mfderiv, mfderiv_id]
  rfl

/-- A vector of a concatenated and mapped frame. -/
theorem frame_apply {E F G : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    [AddCommGroup F] [Module ℝ F] [FiniteDimensional ℝ F] [AddCommGroup G] [Module ℝ G]
    (s : Basis (Fin (finrank ℝ E)) ℝ E) (t : Basis (Fin (finrank ℝ F)) ℝ F)
    (A : (E × F) ≃ₗ[ℝ] G) {n : ℕ} (hn : finrank ℝ (E × F) = n) (k : Fin n)
    (z : Fin (finrank ℝ E) ⊕ Fin (finrank ℝ F))
    (hk : (_root_.Orientation.finSumFinrankEquiv ℝ E F z : ℕ) = k) :
    (((s.prod t).reindex (_root_.Orientation.finSumFinrankEquiv ℝ E F)).map A).reindex
      (finCongr hn) k = A ((s.prod t) z) := by
  have h : (_root_.Orientation.finSumFinrankEquiv ℝ E F).symm ((finCongr hn).symm k) = z :=
    (Equiv.symm_apply_eq _).2 (Fin.ext hk.symm)
  simp only [Basis.reindex_apply, Basis.map_apply, h]

/-- Where a function vanishes at a point and is not negative just along a curve, it does not fall
along the velocity. -/
theorem differential_apply_nonneg {P : Type*} [TopologicalSpace P]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) P] {g : P × EuclideanSpace ℝ (Fin 2) → ℝ} {x : P}
    (hg : MDifferentiableAt ((𝓡 2).prod (𝓡 2)) 𝓘(ℝ, ℝ) g (x, 0)) (h0 : g (x, 0) = 0)
    {v : EuclideanSpace ℝ (Fin 2)} (hpos : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 ≤ g (x, t • v)) :
    0 ≤ Canon.differential ((𝓡 2).prod (𝓡 2)) 𝓘(ℝ, ℝ) g (x, 0) (0, v) := by
  have hcur : HasMFDerivAt 𝓘(ℝ, ℝ) ((𝓡 2).prod (𝓡 2)) (fun t : ℝ => (x, t • v)) (0 : ℝ)
      ((0 : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2)).prod (ContinuousLinearMap.toSpanSingleton ℝ v)) :=
    (hasMFDerivAt_const x (0 : ℝ)).prodMk
      (ContinuousLinearMap.toSpanSingleton ℝ v).hasFDerivAt.hasMFDerivAt
  have hg' : MDifferentiableAt ((𝓡 2).prod (𝓡 2)) 𝓘(ℝ, ℝ) g (x, (0 : ℝ) • v) := by rwa [zero_smul]
  let L : ℝ →L[ℝ] ℝ := (Canon.differential ((𝓡 2).prod (𝓡 2)) 𝓘(ℝ, ℝ) g (x, (0 : ℝ) • v)).comp
    ((0 : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2)).prod (ContinuousLinearMap.toSpanSingleton ℝ v))
  have h2 : HasFDerivAt (fun t : ℝ => g (x, t • v)) L 0 :=
    (HasMFDerivAt.comp (f := fun t : ℝ => (x, t • v)) (0 : ℝ) hg'.hasMFDerivAt hcur).hasFDerivAt
  have key : ∀ z, z = (x, (0 : EuclideanSpace ℝ (Fin 2))) →
      Canon.differential ((𝓡 2).prod (𝓡 2)) 𝓘(ℝ, ℝ) g z (0, v) =
      Canon.differential ((𝓡 2).prod (𝓡 2)) 𝓘(ℝ, ℝ) g (x, 0) (0, v) := by
    rintro z rfl
    rfl
  have h3 : HasDerivAt (fun t : ℝ => g (x, t • v))
      (Canon.differential ((𝓡 2).prod (𝓡 2)) 𝓘(ℝ, ℝ) g (x, 0) (0, v)) 0 :=
    h2.hasDerivAt.congr_deriv ((congrArg
      (Canon.differential ((𝓡 2).prod (𝓡 2)) 𝓘(ℝ, ℝ) g (x, (0 : ℝ) • v))
      (show ((0 : EuclideanSpace ℝ (Fin 2)), (1 : ℝ) • v) = (0, v) by rw [one_smul])).trans
        (key _ (by rw [zero_smul])))
  refine ge_of_tendsto (h3.tendsto_slope.mono_left (nhdsGT_le_nhdsNE (0 : ℝ))) ?_
  filter_upwards [hpos, eventually_mem_nhdsWithin] with t ht (ht0 : 0 < t)
  rw [slope_def_field, sub_zero, zero_smul, h0, sub_zero]
  exact div_nonneg ht ht0.le

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M]

/-- A level copy seen through a diffeomorphism preserving orientation is a level copy. -/
private theorem IsLevelCopy.comp_diffeomorph {N : Cerf.Node M} {o : Manifold.Orientation (𝓡 4) M}
    {Y Y' : ClosedOrientedManifold 3} {j : Y'.carrier → M} (h : IsLevelCopy N o Y' j)
    (φ : Y.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ Y'.carrier)
    (hφ : (Manifold.Orientation.ofOther Y.orientation).Preserves
      (Manifold.Orientation.ofOther Y'.orientation) φ) :
    IsLevelCopy N o Y (j ∘ φ) := by
  obtain ⟨hj, hemb, hran, hinj, hrk, hor⟩ := h
  have hd : ∀ y v, mfderiv (𝓡 3) (𝓡 4) (j ∘ φ) y v =
      mfderiv (𝓡 3) (𝓡 4) j (φ y) (mfderiv (𝓡 3) (𝓡 3) φ y v) := fun y v => by
    rw [mfderiv_comp y (hj.mdifferentiableAt (by simp)) (φ.contMDiff.mdifferentiableAt (by simp))]
    rfl
  refine ⟨hj.comp φ.contMDiff, hemb.comp φ.toHomeomorph.isEmbedding,
    (φ.toEquiv.surjective.range_comp j).trans hran,
    fun y a a' e' => ?_, hrk, fun y b c hc0 hcs => ?_⟩
  · rw [hd, hd] at e'
    exact (φ.mfderivToContinuousLinearEquiv (by simp) y).injective (hinj (φ y) e')
  obtain ⟨A, hA, hAo⟩ := hφ y
  let A' : EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 3) := A
  let b₀ : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3)))) ℝ (EuclideanSpace ℝ (Fin 3)) := b
  have key := hor (φ y) ((b₀.map A').reindex (finCongr A'.finrank_eq)) c hc0 fun i =>
    (hcs i).trans ((hd y (b i)).trans (congrArg (mfderiv (𝓡 3) (𝓡 4) j (φ y))
      ((hA (b i)).symm.trans (by simp [b₀, A']; rfl))))
  refine Iff.trans ?_ key
  let ro : _root_.Orientation ℝ (EuclideanSpace ℝ (Fin 3))
      (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3)))) :=
    (Manifold.Orientation.ofOther Y.orientation).toFun y
  have hAo' : _root_.Orientation.reindex ℝ (EuclideanSpace ℝ (Fin 3)) (finCongr A'.finrank_eq)
      (_root_.Orientation.map _ A' ro) =
      (Manifold.Orientation.ofOther Y'.orientation).toFun (φ y) := hAo
  have hb : ((b₀.map A').reindex (finCongr A'.finrank_eq)).orientation =
      _root_.Orientation.reindex ℝ (EuclideanSpace ℝ (Fin 3)) (finCongr A'.finrank_eq)
        (_root_.Orientation.map _ A' b₀.orientation) := by
    rw [← Basis.orientation_map, ← Basis.orientation_reindex]
  show b₀.orientation = ro ↔ _
  constructor
  · intro he
    exact hb.trans (he ▸ hAo')
  · intro he
    exact (_root_.Orientation.map _ A').injective
      ((_root_.Orientation.reindex ℝ (EuclideanSpace ℝ (Fin 3)) (finCongr A'.finrank_eq)).injective
        ((hb.symm.trans he).trans hAo'.symm))

variable {T : Trisection.Diagram} {X : Manifold.OrientedManifold.{0} (𝓡 4)}
  {Φ : T.surface.carrier × EuclideanSpace ℝ (Fin 2) → X.carrier} {piece : Fin 3 → Set X.carrier}
  {f : EuclideanSpace ℝ (Fin 4) → X.carrier}
  {e : T.surface.carrier × EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 4)}

/-- The opened map sends the thickened surface to the first axis of the tube. -/
theorem IsPieceData.openedMap_horizontal (hd : IsPieceData T Φ piece 0 f e)
    (h : IsDiagramTube T X Φ piece) (x : T.surface.carrier) {v : EuclideanSpace ℝ (Fin 1)}
    (hv : ‖v‖ < 1) : openedMap Φ f (e (x, horizontal v)) = Φ (x, horizontal v) := by
  have habs : |v 0| < 1 := by
    simpa [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.sqrt_sq_eq_abs] using hv
  have hang : (if 0 ≤ v 0 then (0 : ℝ) else π) ∈ Icc 0 π := by
    split_ifs <;> constructor <;> linarith [Real.pi_pos]
  rw [horizontal_eq_polar, hd.openedMap_polar h x ⟨abs_nonneg _, habs⟩ hang,
    openedAngle_zero hang]

/-- The orientation of a copy of the level of a cut along the first opened piece, in which the
thickened surface is the first axis of the tube, is the one for which the surface followed by the
axis is positive. -/
theorem orientation_eq_of_levelCopy (h : IsDiagramTube T X Φ piece)
    {o o₁ : Manifold.Orientation (𝓡 3) (PieceSplitting.boundary (T.k 0)).carrier}
    {c : T.surface.carrier × EuclideanSpace ℝ (Fin 1) → (PieceSplitting.boundary (T.k 0)).carrier}
    (hc : IsLocalDiffeomorph ((𝓡 2).prod (𝓡 1)) (𝓡 3) ∞ c)
    (ho : (T.surface.orientation.prod (Manifold.Orientation.euclidean 1)).Preserves
      (Manifold.Orientation.ofOther (orientedBoundary (T.k 0) o).orientation) c)
    {N : Cerf.Node X.carrier} (hN : N.IsRegular)
    (hle : ∀ y, N.cut y ≤ 0 ↔ y ∈ openedPart Φ piece 0)
    {j : (PieceSplitting.boundary (T.k 0)).carrier → X.carrier}
    (hcopy : IsLevelCopy N X.orientation (orientedBoundary (T.k 0) o₁) j)
    (hval : ∀ x w, j (c (x, w)) = Φ (x, horizontal (shrink 1 w))) : o₁ = o := by
  have := h.connectedSpace_surface
  rcases Manifold.Orientation.eq_or_eq_neg o₁ o with ho' | ho'
  · exact ho'
  exfalso
  obtain ⟨hjs, -, hran, -, hrk, hor⟩ := hcopy
  set τ := N.cut
  have hτ : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ τ := hN.contMDiff_cut
  have hreg := hN.mfderiv_ne_zero
  have hmem : ∀ y, τ (j y) = 0 := fun y => (hran ▸ mem_range_self y : j y ∈ N.level)
  -- the frames at a point of the surface
  obtain ⟨x⟩ : Nonempty T.surface.carrier := inferInstance
  obtain ⟨A, hA, hAo⟩ := ho (x, 0)
  obtain ⟨B, hB, hBo⟩ := h.preserves (x, 0)
  let A' : (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 3) := A
  let B' : (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 4) := B
  have : Nonempty (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))) := ⟨⟨0, by simp⟩⟩
  let os : _root_.Orientation ℝ (EuclideanSpace ℝ (Fin 2))
      (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))) := T.surface.orientation.toFun x
  let s : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))) ℝ (EuclideanSpace ℝ (Fin 2)) :=
    (finBasis ℝ (EuclideanSpace ℝ (Fin 2))).adjustToOrientation os
  have hs : s.orientation = os := Basis.orientation_adjustToOrientation _ _
  let e₁ := (EuclideanSpace.basisFun (Fin 1) ℝ).toBasis.reindex
    (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 1)).symm)
  let e₂ := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.reindex
    (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2)).symm)
  let b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3)))) ℝ (EuclideanSpace ℝ (Fin 3)) :=
    (((s.prod e₁).reindex (_root_.Orientation.finSumFinrankEquiv ℝ _ _)).map A').reindex
      (finCongr A'.finrank_eq)
  let p : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 4)))) ℝ (EuclideanSpace ℝ (Fin 4)) :=
    (((s.prod e₂).reindex (_root_.Orientation.finSumFinrankEquiv ℝ _ _)).map B').reindex
      (finCongr B'.finrank_eq)
  have hb : b.orientation =
      (Manifold.Orientation.ofOther (orientedBoundary (T.k 0) o).orientation).toFun (c (x, 0)) := by
    rw [← hAo]
    simp only [b]
    rw [Basis.orientation_reindex, Basis.orientation_map,
      ← _root_.Orientation.prod_basis_orientation, hs]
    simp only [e₁]
    rw [Basis.orientation_reindex]
    rfl
  have hp : p.orientation = X.orientation.toFun (Φ (x, 0)) := by
    rw [← hBo]
    simp only [p]
    rw [Basis.orientation_reindex, Basis.orientation_map,
      ← _root_.Orientation.prod_basis_orientation, hs]
    simp only [e₂]
    rw [Basis.orientation_reindex]
    rfl
  have hjc : ∀ u a, mfderiv (𝓡 3) (𝓡 4) j (c (x, 0)) (A' (u, a)) = B' (u, horizontal a) := by
    intro u a
    have h0 : Prod.map id (fun w : EuclideanSpace ℝ (Fin 1) => horizontal (shrink 1 w))
        (x, (0 : EuclideanSpace ℝ (Fin 1))) = (x, (0 : EuclideanSpace ℝ (Fin 2))) :=
      Prod.ext rfl (by simp [shrink])
    have hm : MDifferentiableAt ((𝓡 2).prod (𝓡 1)) ((𝓡 2).prod (𝓡 2))
        (Prod.map (id : T.surface.carrier → T.surface.carrier)
          fun w : EuclideanSpace ℝ (Fin 1) => horizontal (shrink 1 w)) (x, 0) :=
      mdifferentiableAt_id.prodMap (horizontal.mdifferentiableAt.comp _
        ((isLocalDiffeomorph_shrink one_pos).contMDiff.mdifferentiableAt (by simp)))
    have h1 := mfderiv_comp (x, (0 : EuclideanSpace ℝ (Fin 1))) (hjs.mdifferentiableAt (by simp))
      (hc.contMDiff.mdifferentiableAt (by simp))
    have h2 := mfderiv_comp (g := Φ) (x, (0 : EuclideanSpace ℝ (Fin 1)))
      ((h.isLocalDiffeomorph _).mdifferentiableAt (by simp)) hm
    rw [show j ∘ c = Φ ∘ Prod.map id fun w => horizontal (shrink 1 w) from
      funext fun q => hval q.1 q.2, h2] at h1
    have h3 := (DFunLike.congr_fun h1 (u, a)).symm
    refine (congrArg (mfderiv (𝓡 3) (𝓡 4) j (c (x, 0))) (hA (u, a))).trans (h3.trans ?_)
    have key : ∀ z, z = (x, (0 : EuclideanSpace ℝ (Fin 2))) →
        mfderiv ((𝓡 2).prod (𝓡 2)) (𝓡 4) Φ z ((u, horizontal a) :
          EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) = B' (u, horizontal a) := by
      rintro z rfl
      exact (hB _).symm
    exact (congrArg (mfderiv ((𝓡 2).prod (𝓡 2)) (𝓡 4) Φ _) (mfderiv_axis x u a)).trans (key _ h0)
  have hlev : ∀ v, Canon.differential (𝓡 4) 𝓘(ℝ, ℝ) τ (j (c (x, 0)))
      (mfderiv (𝓡 3) (𝓡 4) j (c (x, 0)) v) = 0 := fun v => by
    have h1 := mfderiv_comp (c (x, 0)) (hτ.mdifferentiableAt (by simp) (x := j (c (x, 0))))
      (hjs.mdifferentiableAt (by simp))
    rw [show τ ∘ j = fun _ => (0 : ℝ) from funext hmem, mfderiv_const] at h1
    exact (DFunLike.congr_fun h1 v).symm
  -- the outer normal
  have hj0 : j (c (x, 0)) = Φ (x, 0) := by
    rw [hval]
    simp [shrink]
  set e' : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  have hout : 0 ≤ Canon.differential (𝓡 4) 𝓘(ℝ, ℝ) τ (Φ (x, 0)) (B' (0, -e')) := by
    have hd0 := mfderiv_comp (x, (0 : EuclideanSpace ℝ (Fin 2)))
      (hτ.mdifferentiableAt (by simp)) ((h.isLocalDiffeomorph _).mdifferentiableAt (by simp))
    refine le_of_le_of_eq (differential_apply_nonneg (g := τ ∘ Φ) (x := x) (v := -e')
      ((hτ.comp h.isLocalDiffeomorph.contMDiff).mdifferentiableAt (by simp))
      (show τ (Φ (x, 0)) = 0 from hj0 ▸ hmem _) ?_) ((DFunLike.congr_fun hd0 _).trans ?_)
    · filter_upwards [eventually_mem_nhdsWithin,
        nhdsWithin_le_nhds (eventually_lt_nhds one_pos)] with t (ht : 0 < t) ht1
      refine le_of_not_ge fun hle' => ?_
      have := (h.mem_openedPart_zero_iff x (by simp [e', norm_smul, abs_of_pos ht, ht1.le])).1
        ((hle _).1 hle')
      simp [e'] at this
      linarith
    · exact congrArg (mfderiv (𝓡 4) 𝓘(ℝ, ℝ) τ (Φ (x, 0))) (hB (0, -e')).symm
  -- the basis beginning with it
  let w : Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3)) + 1) → EuclideanSpace ℝ (Fin 4) :=
    Fin.cons (B' (0, -e')) fun i => mfderiv (𝓡 3) (𝓡 4) j (c (x, 0)) (b i)
  have hw : w (Fin.cast (by simp) (0 : Fin 4)) = -p (Fin.cast (by simp) (3 : Fin 4)) ∧
      ∀ i : Fin 3, w (Fin.cast (by simp) i.succ) = p (Fin.cast (by simp) i.castSucc) := by
    have hs1 : finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := finrank_euclideanSpace_fin
    have hs2 : finrank ℝ (EuclideanSpace ℝ (Fin 1)) = 1 := finrank_euclideanSpace_fin
    have hp : ∀ (k : Fin 4) z, (_root_.Orientation.finSumFinrankEquiv ℝ
        (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) z : ℕ) = k →
        p (Fin.cast (by simp) k) = B' ((s.prod e₂) z) := fun k z hz =>
      frame_apply s e₂ B' _ _ z hz
    have hb : ∀ (k : Fin 3) z, (_root_.Orientation.finSumFinrankEquiv ℝ
        (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 1)) z : ℕ) = k →
        w (Fin.cast (by simp) k.succ) = B' (((s.prod e₁) z).1, horizontal ((s.prod e₁) z).2) :=
      fun k z hz => (congrArg (mfderiv (𝓡 3) (𝓡 4) j (c (x, 0)))
        (frame_apply s e₁ A' A'.finrank_eq (Fin.cast (by simp) k) z hz)).trans (hjc _ _)
    refine ⟨?_, fun i => ?_⟩
    · rw [hp 3 (Sum.inr (Fin.cast hs1.symm 1))
        (by simp [_root_.Orientation.finSumFinrankEquiv, hs1]), ← map_neg]
      show B' (0, -e') = _
      congr 1
      simp [e₂, e', finCongr]
    · fin_cases i
      · rw [hp _ (Sum.inl (Fin.cast hs1.symm 0)) (by simp [_root_.Orientation.finSumFinrankEquiv]),
          hb _ (Sum.inl (Fin.cast hs1.symm 0)) (by simp [_root_.Orientation.finSumFinrankEquiv])]
        simp
      · rw [hp _ (Sum.inl (Fin.cast hs1.symm 1)) (by simp [_root_.Orientation.finSumFinrankEquiv]),
          hb _ (Sum.inl (Fin.cast hs1.symm 1)) (by simp [_root_.Orientation.finSumFinrankEquiv])]
        simp
      · rw [hp _ (Sum.inr (Fin.cast hs1.symm 0))
            (by simp [_root_.Orientation.finSumFinrankEquiv, hs1]),
          hb _ (Sum.inr (Fin.cast hs2.symm 0))
            (by simp [_root_.Orientation.finSumFinrankEquiv, hs1])]
        congr 1
        refine Prod.ext (by simp) ?_
        ext l
        fin_cases l <;> simp [e₁, e₂, finCongr, horizontal_apply]
  have hspan : ⊤ ≤ Submodule.span ℝ (range w) := by
    rw [← p.span_eq, Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    obtain ⟨k', rfl⟩ : ∃ k' : Fin 4, k = Fin.cast (by simp) k' :=
      ⟨Fin.cast (by simp) k, Fin.ext rfl⟩
    refine Fin.lastCases ?_ (fun i => ?_) k'
    · rw [SetLike.mem_coe, ← neg_neg (p _)]
      exact neg_mem (Submodule.subset_span ⟨_, hw.1⟩)
    · exact Submodule.subset_span ⟨_, hw.2 i⟩
  let C : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 4)))) ℝ (EuclideanSpace ℝ (Fin 4)) :=
    (basisOfTopLeSpanOfCardEqFinrank w hspan (by simp)).reindex (finCongr hrk)
  have hC : ∀ k, C (Fin.cast hrk k) = w k := fun k => by simp [C, finCongr]
  let Dh : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ :=
    Canon.differential (𝓡 4) 𝓘(ℝ, ℝ) τ (j (c (x, 0)))
  have hne : Dh ≠ 0 := hreg _ (hmem (c (x, 0)))
  have hDh : ∀ i, Dh (w (Fin.succ i)) = 0 := fun i => hlev (b i)
  have hD0 : 0 < Dh (w 0) := by
    have hle0 : 0 ≤ Dh (w 0) := by
      show 0 ≤ Canon.differential (𝓡 4) 𝓘(ℝ, ℝ) τ (j (c (x, 0))) (B' (0, -e'))
      rw [hj0]
      exact hout
    refine hle0.lt_of_ne fun h0 => hne (ContinuousLinearMap.coe_inj.1 ?_)
    refine C.ext fun k => ?_
    obtain ⟨k, rfl⟩ : ∃ k', k = Fin.cast hrk k' := ⟨Fin.cast hrk.symm k, Fin.ext rfl⟩
    simp only [ContinuousLinearMap.coe_coe, ContinuousLinearMap.toLinearMap_zero,
      LinearMap.zero_apply]
    rw [hC]
    refine Fin.cases ?_ (fun i => ?_) k
    · exact h0.symm
    · exact hDh i
  have hC0 : 0 < Dh (C (Fin.cast hrk 0)) := by rwa [hC]
  have key := hor (c (x, 0)) b C hC0 fun i => hC i.succ
  have hCo : C.orientation = X.orientation.toFun (j (c (x, 0))) := by
    rw [hj0, ← hp]
    refine orientation_eq_of_cons_neg (by simp) p C ?_ fun i => ?_
    · exact (hC (Fin.cast (by simp) (0 : Fin 4))).trans hw.1
    · exact (hC (Fin.cast (by simp) i.succ)).trans (hw.2 i)
  have h1 := key.2 hCo
  rw [ho', show (Manifold.Orientation.ofOther (orientedBoundary (T.k 0) (-o)).orientation) =
    -o from Manifold.Orientation.ofOther_toOther _] at h1
  rw [show (Manifold.Orientation.ofOther (orientedBoundary (T.k 0) o).orientation) =
    o from Manifold.Orientation.ofOther_toOther _] at hb
  exact Module.Ray.ne_neg_self _ (hb.symm.trans h1)

/-- The boundary of the first model is a copy of the level of a cut along the first opened piece,
the surface followed by the first axis of the tube being positive in it. -/
theorem IsPieceData.exists_levelCopy (hd : IsPieceData T Φ piece 0 f e)
    (h : IsDiagramTube T X Φ piece)
    {o : Manifold.Orientation (𝓡 3) (PieceSplitting.boundary (T.k 0)).carrier}
    {c : T.surface.carrier × EuclideanSpace ℝ (Fin 1) → (PieceSplitting.boundary (T.k 0)).carrier}
    (hc : IsLocalDiffeomorph ((𝓡 2).prod (𝓡 1)) (𝓡 3) ∞ c)
    (hce : ∀ x w, PieceSplitting.incl (c (x, w)) = e (x, horizontal (shrink 1 w)))
    (ho : (T.surface.orientation.prod (Manifold.Orientation.euclidean 1)).Preserves
      (Manifold.Orientation.ofOther (orientedBoundary (T.k 0) o).orientation) c)
    {τ : X.carrier → ℝ} (hτ : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ τ)
    (hle : ∀ y, τ y ≤ 0 ↔ y ∈ openedPart Φ piece 0)
    (hlt : ∀ y, τ y < 0 ↔ y ∈ interior (openedPart Φ piece 0))
    (hreg : ∀ y, τ y = 0 → Canon.differential (𝓡 4) 𝓘(ℝ, ℝ) τ y ≠ 0) :
    (∀ x w, openedMap Φ f (PieceSplitting.incl (c (x, w))) = Φ (x, horizontal (shrink 1 w))) ∧
      ∀ N : Cerf.Node X.carrier, N.cut = τ →
        IsLevelCopy N X.orientation (orientedBoundary (T.k 0) o)
          (fun y => openedMap Φ f (PieceSplitting.incl y)) := by
  have := h.compactSpace
  have := h.connectedSpace_surface
  set j : (PieceSplitting.boundary (T.k 0)).carrier → X.carrier :=
    fun y => openedMap Φ f (PieceSplitting.incl y) with hj
  have hval : ∀ x w, j (c (x, w)) = Φ (x, horizontal (shrink 1 w)) := fun x w => by
    rw [hj]
    dsimp only
    rw [hce]
    exact hd.openedMap_horizontal h x (norm_shrink_lt one_pos w)
  refine ⟨hval, fun N hN => ?_⟩
  have hinM : ∀ y : (PieceSplitting.boundary (T.k 0)).carrier,
      PieceSplitting.incl y ∈ Trisection.model (T.k 0) := fun y =>
    (Model.isClosed_model _).frontier_subset (PieceSplitting.range_incl ▸ mem_range_self y)
  have hmem : ∀ y, τ (j y) = 0 := fun y => by
    refine le_antisymm ((hle _).2 ((hd.image_openedMap h).subset ⟨_, hinM y, rfl⟩))
      (not_lt.1 fun h0 => ?_)
    have hi := (hd.mem_interior_iff h (hinM y)).1 ((hlt _).1 h0)
    rw [Model.interior_model] at hi
    exact (show Model.height (T.k 0) (PieceSplitting.incl y) < 0 from hi).ne
      (PieceSplitting.height_incl y)
  -- smooth immersion
  have hloc : ∀ y, ∃ G, IsLocalDiffeomorphAt (𝓡 4) (𝓡 4) ∞ G (PieceSplitting.incl y) ∧
      j =ᶠ[𝓝 y] G ∘ PieceSplitting.incl := fun y => by
    obtain ⟨G, hG, hFG⟩ := hd.exists_localDiffeomorph h (hinM y)
    exact ⟨G, hG, (tendsto_nhdsWithin_iff.2 ⟨PieceSplitting.continuous_incl.continuousAt,
      Eventually.of_forall hinM⟩).eventually hFG⟩
  have hjs : ContMDiff (𝓡 3) (𝓡 4) ∞ j := fun y => by
    obtain ⟨G, hG, he⟩ := hloc y
    exact (hG.contMDiffAt.comp y PieceSplitting.contMDiff_incl.contMDiffAt).congr_of_eventuallyEq he
  have hjd : ∀ y, Injective (mfderiv (𝓡 3) (𝓡 4) j y) := fun y => by
    obtain ⟨G, hG, he⟩ := hloc y
    rw [he.mfderiv_eq, mfderiv_comp y (hG.contMDiffAt.mdifferentiableAt (by simp))
      (PieceSplitting.contMDiff_incl.mdifferentiableAt (by simp))]
    exact ((hG.mfderivToContinuousLinearEquiv (by simp)).injective).comp
      (PieceSplitting.injective_mfderiv_incl y)
  have hji : Injective j := fun y z e' =>
    PieceSplitting.incl_injective (hd.injOn_openedMap h (hinM y) (hinM z) e')
  have hran : range j = {y | τ y = 0} := by
    refine Subset.antisymm (range_subset_iff.2 hmem) fun z (hz : τ z = 0) => ?_
    obtain ⟨q, hq, rfl⟩ := (hd.image_openedMap h).ge ((hle z).1 hz.le)
    have hqf : q ∈ frontier (Trisection.model (T.k 0)) := by
      rw [(Model.isClosed_model _).frontier_eq]
      exact ⟨hq, fun hi => ((hlt _).2 ((hd.mem_interior_iff h hq).2 hi)).ne hz⟩
    obtain ⟨y, rfl⟩ := PieceSplitting.range_incl.ge hqf
    exact mem_range_self y
  -- a copy of the level and the orientation it gives
  have hN0 : N.cut = τ := hN
  set N₀ : Cerf.Node X.carrier := ⟨τ, 0, Fin.elim0⟩ with hN₀
  have hreg₀ : N₀.IsRegular := ⟨hτ, fun y hy => hreg y hy,
    ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩⟩
  obtain ⟨Y', j', hY'⟩ := exists_isLevelCopy hreg₀ X.orientation
  obtain ⟨ψ, hψ, hψj⟩ := hY'.exists_lift hreg₀ hjs hmem
  have hψd : ∀ y, Bijective (mfderiv (𝓡 3) (𝓡 3) ψ y) := fun y => by
    have hi : Injective (mfderiv (𝓡 3) (𝓡 3) ψ y) := fun a a' e' => hjd y (by
      rw [show j = j' ∘ ψ from (funext hψj).symm,
        mfderiv_comp y (hY'.1.mdifferentiableAt (by simp)) (hψ.mdifferentiableAt (by simp))]
      exact congrArg (mfderiv (𝓡 3) (𝓡 4) j' (ψ y)) e')
    let D : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) := mfderiv (𝓡 3) (𝓡 3) ψ y
    exact ⟨hi, (LinearMap.injective_iff_surjective (f := D.toLinearMap)).1 hi⟩
  have hψl : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ ψ := fun y =>
    Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
      BoundarylessManifold.isInteriorPoint (Eventually.of_forall fun z => hψ z) (hψd y)
  have hψb : Bijective ψ := by
    refine ⟨fun a b e' => hji (by rw [← hψj a, e', hψj b]), fun z => ?_⟩
    have hz : j' z ∈ range j := hran ▸ (hY'.2.2.1 ▸ mem_range_self z : j' z ∈ N₀.level)
    obtain ⟨y, hy⟩ := hz
    exact ⟨y, hY'.2.1.injective ((hψj y).trans hy)⟩
  set φ := hψl.diffeomorphOfBijective hψb
  set o₁ : Manifold.Orientation (𝓡 3) (PieceSplitting.boundary (T.k 0)).carrier :=
    (Manifold.Orientation.ofOther Y'.orientation).comap ψ (hψ.of_le (by simp)) hψd
  have hcopy : IsLevelCopy N₀ X.orientation (orientedBoundary (T.k 0) o₁) j := by
    have := hY'.comp_diffeomorph (Y := orientedBoundary (T.k 0) o₁) φ (by
      show (Manifold.Orientation.ofOther o₁.toOther).Preserves _ ψ
      rw [Manifold.Orientation.ofOther_toOther]
      exact Manifold.Orientation.preserves_comap _ ψ (hψ.of_le (by simp)) hψd)
    rwa [show j' ∘ φ = j from funext hψj] at this
  suffices ho₁ : o₁ = o by
    rw [ho₁] at hcopy
    obtain ⟨h1, h2, h3, h4, h5⟩ := hcopy
    exact ⟨h1, h2, h3.trans (by simp [Cerf.Node.level, hN0, hN₀]), h4, hN0 ▸ h5⟩
  exact orientation_eq_of_levelCopy h hc ho hreg₀ hle hcopy hval

end HandleCalculus

end
