/-
Copies of space over a plane straightened into the collar.
-/
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.Equivariant
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.Splitting.Basic
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.Stabilise.Prepare
import Canon.Trisection.Proofs.Standard.SideMove

/-!
# Straightening a copy of space over a plane of the frontier

A copy of `ℝ² × ℝ` astride the frontier of a side over an embedded plane differs on a ball from
the product of that plane in the collar by a move of the side: the change between the two fixes
the plane and keeps the side, so its determinant at the centre is positive.

## Main results

* `HandleCalculus.Standard.exists_planeMove`: the move.
* `HandleCalculus.Standard.exists_move_of_isFlowMovable`: flow moves are ends of isotopies.
-/

open Set Function Metric Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace HandleCalculus.Standard

open Canon Bends

/-- A map of space which fixes a plane pointwise and keeps its sides has positive determinant at
the origin, if that is not zero. -/
theorem det_pos_of_fixes_plane {f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {O : Set (EuclideanSpace ℝ (Fin 3))} (hO : IsOpen O) (h0 : (0 : EuclideanSpace ℝ (Fin 3)) ∈ O)
    (hf : ContDiffOn ℝ ∞ f O) (hside : ∀ q ∈ O, f q 0 < 0 ↔ q 0 < 0)
    (hfix : ∀ q ∈ O, q 0 = 0 → f q = q)
    (hdet : LinearMap.det (fderiv ℝ f 0).toLinearMap ≠ 0) :
    0 < LinearMap.det (fderiv ℝ f 0).toLinearMap := by
  have hd : HasFDerivAt f (fderiv ℝ f 0) 0 :=
    ((hf.contDiffAt (hO.mem_nhds h0)).differentiableAt (by simp)).hasFDerivAt
  set L := fderiv ℝ f 0 with hL
  have hline : ∀ j : Fin 3, HasDerivAt (fun t : ℝ => f (t • EuclideanSpace.single j (1 : ℝ)))
      (L (EuclideanSpace.single j 1)) 0 := fun j => by
    have hlin : HasDerivAt (fun t : ℝ => t • EuclideanSpace.single j (1 : ℝ))
        (EuclideanSpace.single j (1 : ℝ)) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single j (1 : ℝ))
    exact HasFDerivAt.comp_hasDerivAt (x := (0 : ℝ)) (by rwa [zero_smul]) hlin
  have hev : ∀ j : Fin 3, ∀ᶠ t : ℝ in 𝓝 0, t • EuclideanSpace.single j (1 : ℝ) ∈ O := fun j =>
    ((continuous_id.smul continuous_const).tendsto' (0 : ℝ) 0 (zero_smul ℝ _)).eventually_mem
      (hO.mem_nhds h0)
  -- the derivative fixes the plane
  have hplane : ∀ j : Fin 3, j ≠ 0 → L (EuclideanSpace.single j 1) = EuclideanSpace.single j 1 :=
    fun j hj => (hline j).unique <| by
      have hid : HasDerivAt (fun t : ℝ => t • EuclideanSpace.single j (1 : ℝ))
          (EuclideanSpace.single j (1 : ℝ)) 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single j (1 : ℝ))
      refine hid.congr_of_eventuallyEq ((hev j).mono fun t ht => hfix _ ht ?_)
      simp [hj]
  -- it does not reverse the sides
  have hnonneg : 0 ≤ L (EuclideanSpace.single 0 1) 0 := by
    have hval : HasDerivAt (fun t : ℝ => f (t • EuclideanSpace.single 0 (1 : ℝ)) 0)
        (L (EuclideanSpace.single 0 1) 0) 0 :=
      (EuclideanSpace.proj (0 : Fin 3) :
        EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt
        0 (hline 0)
    refine ge_of_tendsto (b := (0 : ℝ)) (x := 𝓝[>] (0 : ℝ))
      (hasDerivAt_iff_tendsto_slope_zero.1 hval |>.mono_left
      (nhdsWithin_mono (0 : ℝ) fun t ht => ne_of_gt ht)) ?_
    filter_upwards [self_mem_nhdsWithin, (hev 0).filter_mono nhdsWithin_le_nhds] with t
      (ht : 0 < t) htO
    have h00 : f 0 = 0 := hfix 0 h0 rfl
    have hpos : 0 ≤ f (t • EuclideanSpace.single 0 (1 : ℝ)) 0 := not_lt.1 fun hneg => by
      have := (hside _ htO).1 hneg
      simp at this
      linarith
    simp only [zero_add, zero_smul, h00, PiLp.zero_apply, sub_zero, smul_eq_mul]
    exact mul_nonneg (inv_nonneg.2 ht.le) hpos
  set b := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  have hb : LinearMap.det L.toLinearMap = L (EuclideanSpace.single 0 1) 0 := by
    rw [← LinearMap.det_toMatrix b, Matrix.det_fin_three]
    simp [b, LinearMap.toMatrix_apply, hplane]
  rw [hb] at hdet ⊢
  exact lt_of_le_of_ne hnonneg (Ne.symm hdet)

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]

omit [IsManifold (𝓡 3) ∞ M] in
/-- A copy of `ℝ² × ℝ` astride the frontier of a side over an embedded plane is carried on a ball
onto another with the same plane by a move of the side. -/
theorem exists_planeMove {U : Set M} {e e₀ : PlaneLine → M}
    (he : IsLocalDiffeomorph 𝓘(ℝ, PlaneLine) (𝓡 3) ∞ e) (hei : Injective e)
    (he₀ : IsLocalDiffeomorph 𝓘(ℝ, PlaneLine) (𝓡 3) ∞ e₀) (he₀i : Injective e₀)
    (hU : ∀ z, e z ∈ U ↔ z.2 < 0) (hU₀ : ∀ z, e₀ z ∈ U ↔ z.2 < 0)
    (hplane : ∀ u, e (u, 0) = e₀ (u, 0)) (B : ℝ) :
    ∃ H : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M, IsSideMove U H ∧ ∀ z, planeLineSq z ≤ B → H (e z) = e₀ z := by
  have hmk : ∀ {e : PlaneLine → M}, IsLocalDiffeomorph 𝓘(ℝ, PlaneLine) (𝓡 3) ∞ e → Injective e →
      (∀ z, e z ∈ U ↔ z.2 < 0) → IsHalfEmbedding U (e ∘ planeLineCoord) := fun {e} he hei hU =>
    ⟨fun q => (planeLineCoord.toDiffeomorph.isLocalDiffeomorph q).comp _ _ (he _),
      hei.comp planeLineCoord.injective, fun q => hU _⟩
  set e₁ := e₀ ∘ planeLineCoord
  set e₂ := e ∘ planeLineCoord
  have h₁ : IsHalfEmbedding U e₁ := hmk he₀ he₀i hU₀
  have h₂ : IsHalfEmbedding U e₂ := hmk he hei hU
  have hflat : ∀ q, q 0 = 0 → e₁ q = e₂ q := fun q hq => by
    show e₀ (planeLineCoord q) = e (planeLineCoord q)
    rw [show planeLineCoord q = ((planeLineCoord q).1, 0) from Prod.ext rfl hq, hplane]
  obtain ⟨f, O, hO, h0O, hf, hf0, hef, hside, hdet⟩ :=
    exists_transition h₁ h₂ (hflat 0 rfl)
  have hpos := det_pos_of_fixes_plane hO h0O hf (fun q hq => (hside q hq).1)
    (fun q hq hq0 => h₁.injective ((hef q hq).trans (hflat q hq0).symm)) hdet
  obtain ⟨H, hH, hHe⟩ := exists_isSideMove_ball h₁ h₂ hO h0O hf hf0 hef hside hpos (|B| + 1)
  refine ⟨H, hH, fun z hz => ?_⟩
  have hq : planeLineCoord.symm z ∈ closedBall (0 : EuclideanSpace ℝ (Fin 3)) (|B| + 1) := by
    have hn : ‖planeLineCoord.symm z‖ ^ 2 ≤ B := by
      rw [← planeLineSq_coord, ContinuousLinearEquiv.apply_symm_apply]
      exact hz
    rw [mem_closedBall_zero_iff]
    nlinarith [le_abs_self B, norm_nonneg (planeLineCoord.symm z)]
  simpa [e₁, e₂] using hHe _ hq

omit [T2Space M] in
/-- A set moved by flows is carried by the end of an isotopy of the manifold. -/
theorem exists_move_of_isFlowMovable [CompactSpace M] {U V : Set M} (h : IsFlowMovable 3 U V) :
    ∃ e : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M, IsCompactlyIsotopicToId (𝓡 3) e ∧ e '' U = V := by
  induction h with
  | refl =>
    exact ⟨Diffeomorph.refl (𝓡 3) M ∞, (IsIsotopicToIdIn.id (U := univ)).isCompactlyIsotopicToId,
      image_id _⟩
  | tail _ hs ih =>
    obtain ⟨e, he, rfl⟩ := ih
    obtain ⟨ψ, Y, -, hψ, rfl⟩ := hs
    have hone : IsCompactlyIsotopicToId (𝓡 3) (hψ.timeDiffeo 1) :=
      ⟨hψ.timeDiffeo, hψ.contMDiff, hψ.contMDiff.comp (contMDiff_fst.neg.prodMk contMDiff_snd),
        hψ.map_zero, rfl, univ, isCompact_univ, fun _ x hx => absurd (mem_univ x) hx⟩
    refine ⟨e.trans (hψ.timeDiffeo 1),
      (hone.isIsotopicToIdIn_univ.comp he.isIsotopicToIdIn_univ).isCompactlyIsotopicToId, ?_⟩
    rw [Diffeomorph.coe_trans, image_comp]
    rfl

end HandleCalculus.Standard

end
