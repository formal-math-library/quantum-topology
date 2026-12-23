import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Functor.Finger.Piece
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Functor.Split
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Johnson.SphereHandle.Outward
import Canon.Other.Proofs.Lemmas.Manifold.Interval.Orientation
import Canon.Other.Proofs.Lemmas.Manifold.Collar.Change
import Canon.Other.Proofs.Lemmas.Manifold.RibbonGraph.CarriedHalves
import Canon.Other.Proofs.Lemmas.Manifold.RibbonGraph.CoverRegion

/-!
# Cutting off a piece in the collar

A cobordism `C` lying in the collar of `W` as the part above height one is cut off along that
level: if the class extends to the base points on the level so that it restricts to that of `C`,
and the part below is admissible, `W` is a composite of a cobordism and `C`.

## Main results

* `Canon.DecoratedCobordism.IsCollarPiece.exists_isComposite`.
-/

noncomputable section

open Set Filter Function Topology Module
open scoped Manifold ContDiff

namespace Canon.DecoratedCobordism

open CollarStretch Manifold

private abbrev E2 := EuclideanSpace ℝ (Fin 2)

private abbrev E1 := EuclideanSpace ℝ (Fin 1)

variable {r : ℕ} [r.AtLeastTwo] {R S T : DecoratedSurface r}
  {W : DecoratedCobordism R S} {C : DecoratedCobordism T S}
  {ι : T.surface.carrier ≃ₘ⟮𝓡 2, 𝓡 2⟯ S.surface.carrier} {Φ : C.Carrier → W.Carrier}

namespace IsCollarPiece

variable (h : W.IsCollarPiece C ι Φ)
include h

lemma outLevel_nonneg (p : C.Carrier) : 0 ≤ W.bordism.outLevel (Φ p) :=
  h.range_eq.subset (mem_range_self p)

lemma outLevel_apply_inFace (x : T.surface.carrier) :
    W.bordism.outLevel (Φ (C.bordism.inFace x)) = 0 := by
  rw [h.apply_inFace, Bordism.outLevel_cylinderPart]
  rfl

/-- At the incoming surface some vector inwards increases the level and completes the surface
positively, and a vector keeping the level is along the surface. -/
lemma exists_inward (x : T.surface.carrier) :
    ∃ v : E2 × E1, 0 < differential (collarModel 2) 𝓘(ℝ, ℝ) W.bordism.outLevel
        (Φ (C.bordism.inFace x)) v ∧
      PreservesOrientation ((differential (𝓡 2) (collarModel 2) (Φ ∘ C.bordism.inFace) x).coprod
          (ContinuousLinearMap.toSpanSingleton ℝ v)).toLinearMap
        (prodOrientation (T.surface.orientation.orient x) realOrientation)
        (W.bordism.orientation.orient (Φ (C.bordism.inFace x))) ∧
      ∀ u, differential (collarModel 2) 𝓘(ℝ, ℝ) W.bordism.outLevel (Φ (C.bordism.inFace x))
          (differential (collarModel 2) (collarModel 2) Φ (C.bordism.inFace x) u) = (0 : ℝ) →
        u ∈ range (differential (𝓡 2) (collarModel 2) C.bordism.inFace x) := by
  set g := W.bordism.outLevel
  set p : T.surface.Collar := (x, 0) with hp
  set J : T.surface.Collar → W.Carrier := Φ ∘ C.bordism.inCollar
  have hcl := C.bordism.isLocalDiffeomorph_inCollar
  have hJd : MDifferentiableAt (collarModel 2) (collarModel 2) J p :=
    ((h.contMDiff _).comp p (hcl.contMDiff p)).mdifferentiableAt (by simp)
  have hgd : ∀ m, MDifferentiableAt (collarModel 2) 𝓘(ℝ, ℝ) g m := fun m ↦
    W.bordism.contMDiff_outLevel.mdifferentiableAt (by simp)
  have hJ : differential (collarModel 2) (collarModel 2) J p =
      (differential (collarModel 2) (collarModel 2) Φ (C.bordism.inFace x)).comp
        (differential (collarModel 2) (collarModel 2) C.bordism.inCollar p) :=
    differential_comp (h.contMDiff.mdifferentiableAt (by simp))
      (hcl.contMDiff.mdifferentiableAt (by simp))
  set LJ : E2 × E1 →L[ℝ] E2 × E1 := differential (collarModel 2) (collarModel 2) J p with hLJ
  set φ : E2 × E1 →L[ℝ] ℝ :=
    differential (collarModel 2) 𝓘(ℝ, ℝ) g (Φ (C.bordism.inFace x))
  have hLb : Bijective LJ := by
    rw [hJ]
    exact (h.bijective_differential _).comp (Canon.bijective_differential (hcl p) (by simp))
  -- along the surface
  have hface : MDifferentiableAt (𝓡 2) (collarModel 2)
      (fun y : T.surface.carrier ↦ (y, (0 : EuclideanHalfSpace 1))) x :=
    (contMDiff_id.prodMk contMDiff_const : ContMDiff (𝓡 2) (collarModel 2) ∞
      fun y : T.surface.carrier ↦ (y, (0 : EuclideanHalfSpace 1))).mdifferentiableAt (by simp)
  have hin : ∀ a : E2, differential (𝓡 2) (collarModel 2) C.bordism.inFace x a =
      differential (collarModel 2) (collarModel 2) C.bordism.inCollar p (a, (0 : E1)) := fun a ↦ by
    rw [show C.bordism.inFace =
        C.bordism.inCollar ∘ fun y ↦ (y, (0 : EuclideanHalfSpace 1)) from rfl,
      differential_comp (hcl.contMDiff.mdifferentiableAt (by simp)) hface]
    exact congrArg (differential (collarModel 2) (collarModel 2) C.bordism.inCollar p)
      (DFunLike.congr_fun (mfderiv_prod_left (I := 𝓡 2) (I' := 𝓡∂ 1) (x₀ := x)
        (y₀ := (0 : EuclideanHalfSpace 1))) a)
  have hde : ∀ a : E2, differential (𝓡 2) (collarModel 2) (Φ ∘ C.bordism.inFace) x a =
      LJ (a, (0 : E1)) := fun a ↦ by
    exact (DFunLike.congr_fun (mfderiv_comp (g := J) x hJd hface) a).trans
      (congrArg LJ (DFunLike.congr_fun (mfderiv_prod_left (I := 𝓡 2) (I' := 𝓡∂ 1) (x₀ := x)
        (y₀ := (0 : EuclideanHalfSpace 1))) a))
  have hflat : ∀ a : E2, φ (LJ (a, (0 : E1))) = 0 := fun a ↦ by
    rw [← hde]
    have hc := differential_comp (hgd ((Φ ∘ C.bordism.inFace) x))
      ((h.contMDiff.comp C.bordism.contMDiff_inFace).mdifferentiableAt (by simp))
    rw [show g ∘ (Φ ∘ C.bordism.inFace) = fun _ ↦ (0 : ℝ) from funext h.outLevel_apply_inFace,
      differential, mfderiv_const] at hc
    exact (DFunLike.congr_fun hc a).symm
  -- inwards
  set u₀ : E1 := mfderivWithin 𝓘(ℝ) (𝓡∂ 1) halfLineMk (Ici (0 : ℝ)) 0 (1 : ℝ) with hu₀
  have hu₀1 : u₀ 0 = 1 := mfderivWithin_halfLineMk_zero
  have hsplit : ∀ w : E2 × E1, φ (LJ w) = w.2 0 * φ (LJ (0, u₀)) := fun w ↦ by
    have hw : w = (w.1, (0 : E1)) + w.2 0 • ((0 : E2), u₀) := by
      refine Prod.ext (by simp) ?_
      ext i
      rw [Subsingleton.elim i 0]
      simp [hu₀1]
    conv_lhs => rw [hw, map_add, map_add, hflat, zero_add, map_smul, map_smul]
    rfl
  have hnonneg : 0 ≤ φ (LJ (0, u₀)) := by
    set c : ℝ → T.surface.Collar := fun s ↦ (x, halfLineMk s)
    have hu : UniqueMDiffWithinAt 𝓘(ℝ) (Ici (0 : ℝ)) 0 :=
      (uniqueDiffOn_Ici 0 0 self_mem_Ici).uniqueMDiffWithinAt
    have hc0 : c 0 = p := Prod.ext rfl (halfLineMk_of_nonpos le_rfl)
    have hmk : MDifferentiableWithinAt 𝓘(ℝ) (𝓡∂ 1) halfLineMk (Ici (0 : ℝ)) 0 :=
      ((contMDiffOn_halfLineMk (n := ∞)) 0 self_mem_Ici).mdifferentiableWithinAt (by simp)
    have hcd : (mfderivWithin 𝓘(ℝ) (collarModel 2) c (Ici (0 : ℝ)) 0 (1 : ℝ) : E2 × E1) =
        (0, u₀) := by
      rw [mfderivWithin_prodMk (f := fun _ : ℝ ↦ x) mdifferentiableWithinAt_const hmk hu,
        mfderivWithin_const]
      rfl
    have hgJ : MDifferentiableAt (collarModel 2) 𝓘(ℝ, ℝ) (g ∘ J) (c 0) := by
      rw [hc0]
      exact (hgd _).comp p hJd
    have hd : HasFDerivWithinAt (fun s ↦ g (J (c s)))
        (show ℝ →L[ℝ] ℝ from mfderivWithin 𝓘(ℝ) 𝓘(ℝ) ((g ∘ J) ∘ c) (Ici (0 : ℝ)) 0) (Ici 0) 0 :=
      hasMFDerivWithinAt_iff_hasFDerivWithinAt.1 (hgJ.comp_mdifferentiableWithinAt 0
        (mdifferentiableWithinAt_const.prodMk hmk)).hasMFDerivWithinAt
    have hmin : IsLocalMinOn (fun s ↦ g (J (c s))) (Ici 0) 0 := by
      refine Eventually.of_forall fun s ↦ ?_
      show g (J (c 0)) ≤ g (J (c s))
      rw [hc0]
      exact (h.outLevel_apply_inFace x).trans_le (h.outLevel_nonneg _)
    have key := hmin.hasFDerivWithinAt_nonneg hd (y := 1) (mem_posTangentConeAt_of_segment_subset
      (by rw [zero_add, segment_eq_Icc zero_le_one]; exact Icc_subset_Ici_self))
    have hcm := mfderiv_comp_mfderivWithin (f := c) 0 hgJ
      (mdifferentiableWithinAt_const.prodMk hmk) hu
    rw [hcm] at key
    have hgJd : (mfderiv (collarModel 2) 𝓘(ℝ, ℝ) (g ∘ J) p : E2 × E1 →L[ℝ] ℝ) = φ.comp LJ :=
      mfderiv_comp p (hgd _) hJd
    change 0 ≤ (show E2 × E1 →L[ℝ] ℝ from mfderiv (collarModel 2) 𝓘(ℝ, ℝ) (g ∘ J) (c 0))
      (show E2 × E1 from mfderivWithin 𝓘(ℝ) (collarModel 2) c (Ici (0 : ℝ)) 0 (1 : ℝ)) at key
    rw [hc0, hgJd] at key
    exact key.trans_eq (congrArg (φ.comp LJ) hcd)
  have hpos : 0 < φ (LJ (0, u₀)) := by
    refine lt_of_le_of_ne hnonneg fun h0 ↦ ?_
    obtain ⟨y, hy⟩ : ∃ y, cylinderPart W.bordism.outCollar (y, 0) = Φ (C.bordism.inFace x) :=
      ⟨_, (h.apply_inFace x).symm⟩
    have hall : ∀ v, φ v = 0 := fun v ↦ by
      obtain ⟨w, rfl⟩ := hLb.2 v
      rw [hsplit, ← h0, mul_zero]
    have h1 := W.bordism.differential_outLevel_cylinderPart (y, (0 : Icc (0 : ℝ) 1))
      ((0 : E2), ((1 : TangentSpace (𝓡∂ 1) (0 : Icc (0 : ℝ) 1)) : E1))
    rw [hy] at h1
    exact zero_ne_one ((hall _).symm.trans (h1.trans (mfderiv_subtypeVal_Icc_one _)))
  refine ⟨LJ (0, u₀), hpos, ?_, fun u hu ↦ ?_⟩
  · set q : ℝ →L[ℝ] E1 := ContinuousLinearMap.toSpanSingleton ℝ u₀
    have hq : PreservesOrientation q.toLinearMap realOrientation
        ((ManifoldOrientation.halfSpace 1).orient (0 : EuclideanHalfSpace 1)) := by
      have hco := isOrientationPreserving_halfLineCoord (0 : EuclideanHalfSpace 1)
      rw [differential_halfLineCoord] at hco
      refine PreservesOrientation.symm hco fun s ↦ ?_
      show (q s) 0 = s
      simp [q, hu₀1]
    have hJo : PreservesOrientation LJ.toLinearMap
        (prodOrientation (T.surface.orientation.orient x)
          ((ManifoldOrientation.halfSpace 1).orient (0 : EuclideanHalfSpace 1)))
        (W.bordism.orientation.orient (Φ (C.bordism.inFace x))) := by
      rw [hJ]
      exact PreservesOrientation.comp (C.bordism.isOrientationPreserving_inCollar p)
        (h.isOrientationPreserving _)
    have key := ((preservesOrientation_id (T.surface.orientation.orient x)).prodMap hq).comp hJo
    refine (congrArg (fun A : E2 × ℝ →ₗ[ℝ] E2 × E1 ↦ PreservesOrientation A
      (prodOrientation (T.surface.orientation.orient x) realOrientation)
        (W.bordism.orientation.orient (Φ (C.bordism.inFace x)))) ?_).mpr key
    refine LinearMap.ext fun w ↦ ?_
    show differential (𝓡 2) (collarModel 2) (Φ ∘ C.bordism.inFace) x w.1 + w.2 • LJ (0, u₀) =
      LJ (w.1, q w.2)
    rw [hde, ← map_smul, ← map_add]
    refine congrArg LJ (Prod.ext ?_ ?_) <;> simp [q]
  · obtain ⟨w, rfl⟩ := (Canon.bijective_differential (hcl p) (by simp) :
      Bijective (differential (collarModel 2) (collarModel 2) C.bordism.inCollar p)).2 u
    have hz : φ (LJ w) = 0 := by
      rw [hJ]
      exact hu
    rw [hsplit, mul_eq_zero] at hz
    have hw2 : (w : E2 × E1).2 = 0 := by
      ext i
      rw [Subsingleton.elim i 0]
      exact hz.resolve_right hpos.ne'
    exact ⟨(w : E2 × E1).1, (hin _).trans (congrArg _ (Prod.ext rfl hw2.symm))⟩

/-- A point of the graph of `W` on the level is an end of the graph of `C` at the incoming surface,
with colour, sign and framing. -/
lemma crossing (i : Fin T.numPoints) (s : W.graph.Strand) {t : ℝ} (ht : t ∈ W.graph.domain s)
    (hst : W.graph.curve s t = Φ (C.bordism.inFace (T.point i).proj)) :
    W.graph.strandColour s = T.colour i ∧
      0 < (if T.sign i then (-1 : ℝ) else 1) *
        differential (collarModel 2) 𝓘(ℝ, ℝ) W.bordism.outLevel
          (Φ (C.bordism.inFace (T.point i).proj)) (W.graph.velocity s t) ∧
      ∃ a : ℝ, 0 < a ∧ ((W.graph.band s t).2 : E2 × E1) =
        a • differential (𝓡 2) (collarModel 2) (Φ ∘ C.bordism.inFace) (T.point i).proj
          ((if T.sign i then (1 : ℝ) else -1) • (T.point i).2) := by
  set g := W.bordism.outLevel
  set x := (T.point i).proj
  have hmem : W.graph.curve s t ∈ {m | 0 ≤ g m} := hst ▸ h.outLevel_nonneg _
  obtain ⟨e', t', ht', -, hq⟩ := h.strandsAlong_eq.superset ⟨s, t, ht, hmem, rfl⟩
  obtain ⟨hcol, hq'⟩ := Prod.mk.inj hq
  obtain ⟨hband, hray⟩ := Prod.mk.inj hq'
  have hid : ∀ (m : W.Carrier) (v : E2 × E1),
      (differential (collarModel 2) (collarModel 2) id m v : E2 × E1) = v := fun m v ↦ by
    rw [differential, mfderiv_id]
    rfl
  have hcur : C.graph.curve e' t' = C.bordism.inFace x := h.injective
    ((congrArg (fun q : TangentBundle (collarModel 2) W.Carrier ↦ q.proj) hband).symm.trans hst)
  obtain ⟨⟨j, b⟩, hj⟩ := C.graph.endpoint.surjective (Sum.inr (C.endEquiv.symm (Sum.inl i)))
  have hm := C.isMarkedEnd j b _ hj
  rw [C.endEquiv.apply_symm_apply] at hm
  obtain ⟨⟨hmc, hmp, hmv, a, ha, hmf⟩, hbs⟩ := hm
  have hbI : ((b : ℕ) : ℝ) ∈ Icc (0 : ℝ) 1 :=
    ⟨by positivity, by exact_mod_cast Nat.le_of_lt_succ b.isLt⟩
  rcases e' with l | e'
  · exact absurd (hcur.trans hmp.symm) (C.graph.loop_ne_edge l j t' _ hbI)
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (C.graph.injOn_edge (x₁ := (e', t')) ht'
    (x₂ := (j, ((b : ℕ) : ℝ))) hbI (hcur.trans hmp.symm))
  refine ⟨hcol.trans hmc, ?_, a, ha, ?_⟩
  · obtain ⟨v, -, -, hker⟩ := h.exists_inward x
    set D : ℝ := differential (collarModel 2) 𝓘(ℝ, ℝ) g (Φ (C.bordism.inFace x))
      (differential (collarModel 2) (collarModel 2) Φ (C.bordism.inFace x)
        (C.graph.velocity (Sum.inr e') ((b : ℕ) : ℝ)))
    have hD0 : D ≠ 0 := fun h0 ↦ hmv (hker _ h0)
    have hd : HasFDerivWithinAt (fun u ↦ g (Φ (C.graph.curve (Sum.inr e') u)))
        (show ℝ →L[ℝ] ℝ from mfderivWithin 𝓘(ℝ) 𝓘(ℝ) ((g ∘ Φ) ∘ C.graph.curve (Sum.inr e'))
          (Icc (0 : ℝ) 1) ((b : ℕ) : ℝ)) (Icc 0 1) ((b : ℕ) : ℝ) :=
      hasMFDerivWithinAt_iff_hasFDerivWithinAt.1
        (((W.bordism.contMDiff_outLevel.comp h.contMDiff).mdifferentiableAt (by simp)
          ).comp_mdifferentiableWithinAt _
            ((C.graph.contMDiffOn_curve (Sum.inr e') _ hbI).mdifferentiableWithinAt
              (by simp))).hasMFDerivWithinAt
    have hmin : IsLocalMinOn (fun u ↦ g (Φ (C.graph.curve (Sum.inr e') u))) (Icc 0 1)
        ((b : ℕ) : ℝ) := Eventually.of_forall fun u ↦ by
      show g (Φ (C.graph.curve (Sum.inr e') ((b : ℕ) : ℝ))) ≤ _
      rw [hcur]
      exact (h.outLevel_apply_inFace x).trans_le (h.outLevel_nonneg _)
    have hval : ∀ y : ℝ, (show ℝ →L[ℝ] ℝ from mfderivWithin 𝓘(ℝ) 𝓘(ℝ)
        ((g ∘ Φ) ∘ C.graph.curve (Sum.inr e')) (Icc (0 : ℝ) 1) ((b : ℕ) : ℝ)) y = y * D :=
      fun y ↦ by
      have hy : ∀ L : ℝ →L[ℝ] ℝ, L y = y * L 1 := fun L ↦ by
        rw [← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one]
      refine (hy _).trans (congrArg (y * ·) ?_)
      have h2 := DFunLike.congr_fun (mfderiv_comp_mfderivWithin (g := g ∘ Φ)
        (f := C.graph.curve (Sum.inr e')) (s := Icc (0 : ℝ) 1) ((b : ℕ) : ℝ)
        ((W.bordism.contMDiff_outLevel.comp h.contMDiff).mdifferentiableAt (by simp))
        ((C.graph.contMDiffOn_curve (Sum.inr e') _ hbI).mdifferentiableWithinAt (by simp))
        (uniqueDiffOn_Icc one_pos _ hbI).uniqueMDiffWithinAt) (1 : ℝ)
      refine h2.trans ?_
      show mfderiv (collarModel 2) 𝓘(ℝ, ℝ) (g ∘ Φ) (C.graph.curve (Sum.inr e') ((b : ℕ) : ℝ))
        (C.graph.velocity (Sum.inr e') ((b : ℕ) : ℝ)) = D
      rw [hcur]
      exact DFunLike.congr_fun (mfderiv_comp (C.bordism.inFace x)
        (W.bordism.contMDiff_outLevel.mdifferentiableAt (by simp))
        (h.contMDiff.mdifferentiableAt (by simp))) _
    obtain ⟨c, hc, hcv⟩ := hray.subset ⟨1, mem_Ioi.2 one_pos, rfl⟩
    simp only [one_smul, hid] at hcv
    have hvel : differential (collarModel 2) 𝓘(ℝ, ℝ) g (Φ (C.bordism.inFace x))
        (W.graph.velocity s t) = c * D := by
      rw [← hcv, hcur, map_smul]
      rfl
    rw [hvel, ← hbs]
    rcases (by fin_cases b <;> simp : b = 0 ∨ b = 1) with rfl | rfl
    · have h1 := hmin.hasFDerivWithinAt_nonneg hd (y := 1)
        (mem_posTangentConeAt_of_segment_subset (by
          rw [Fin.val_zero, Nat.cast_zero, zero_add, segment_eq_Icc zero_le_one]))
      rw [hval, one_mul] at h1
      simpa using mul_pos hc (lt_of_le_of_ne h1 hD0.symm)
    · have h1 := hmin.hasFDerivWithinAt_nonneg hd (y := -1)
        (mem_posTangentConeAt_of_segment_subset (by
          simp [segment_symm ℝ (1 : ℝ) 0]))
      rw [hval] at h1
      simpa using mul_pos hc (neg_pos.2 (lt_of_le_of_ne (by linarith) hD0))
  · have hb := congrArg (fun q : TangentBundle (collarModel 2) W.Carrier ↦ (q.2 : E2 × E1)) hband
    refine (hid _ _).symm.trans (hb.trans ?_)
    show differential (collarModel 2) (collarModel 2) Φ (C.graph.curve (Sum.inr e') ((b : ℕ) : ℝ))
      (C.graph.edge e' ((b : ℕ) : ℝ)).2 = _
    rw [hcur, hmf, map_smul,
      differential_comp (h.contMDiff.mdifferentiableAt (by simp))
        ((C.bordism.contMDiff_inFace _).mdifferentiableAt (by simp))]
    rfl

/-- The level splits `W` at the incoming surface of `C`. -/
theorem isSplit
    (hsite : ∀ x, W.bordism.outLevel x ≤ 0 →
      Disjoint (connectedComponentIn {p | W.bordism.outLevel p ≤ 0} x) W.bordism.inBoundary →
      (∃ s, CategoryTheory.Projective (W.graph.strandColour s) ∧ ∃ t ∈ W.graph.domain s,
        W.graph.curve s t ∈ connectedComponentIn {p | W.bordism.outLevel p ≤ 0} x) ∨
      ∃ γ : C(Circle, W.Complement),
        (∀ w, (γ w : W.Carrier) ∈ connectedComponentIn {p | W.bordism.outLevel p ≤ 0} x) ∧
          ∀ m : ℤ, RelativeCohomologyOne.toHomologyHom W.omega (loopHomologyClass γ) ≠
            QuotientAddGroup.mk (m : ℂ))
    {c : W.LevelClass T (Φ ∘ C.bordism.inFace)}
    (hc : RelativeCohomologyOne.map (ContinuousMap.id _) (W.mapsTo_levelBasePoints _) c = W.omega)
    (hk : ∀ (k : C(C.Complement, W.Complement)) (hk : MapsTo k (Subtype.val ⁻¹' C.basePoints)
      (Subtype.val ⁻¹' (W.basePoints ∪ (Φ ∘ C.bordism.inFace) '' range T.basePoint))),
      (∀ p, (k p : W.Carrier) = Φ p) → RelativeCohomologyOne.map k hk c = C.omega)
    (hbase : Φ '' C.basePoints ⊆
      W.basePoints ∪ (Φ ∘ C.bordism.inFace) '' range T.basePoint) :
    W.IsSplit T W.bordism.outLevel (Φ ∘ C.bordism.inFace) := by
  have he : ContMDiff (𝓡 2) (collarModel 2) ∞ (Φ ∘ C.bordism.inFace) :=
    h.contMDiff.comp C.bordism.contMDiff_inFace
  have hinj : Injective (Φ ∘ C.bordism.inFace) := h.injective.comp C.bordism.injective_inFace
  have hde : ∀ y, Injective (differential (𝓡 2) (collarModel 2) (Φ ∘ C.bordism.inFace) y) :=
      fun y ↦ by
    rw [differential_comp (h.contMDiff.mdifferentiableAt (by simp))
      ((C.bordism.contMDiff_inFace _).mdifferentiableAt (by simp))]
    exact (h.bijective_differential _).1.comp (C.bordism.injective_differential_inFace y)
  have hmem : ∀ p, Φ p ∈ W.graph.image ↔ p ∈ C.graph.image := fun p ↦ by
    refine ⟨fun hp ↦ ?_, fun hp ↦ (h.image_eq.subset ⟨p, hp, rfl⟩).1⟩
    obtain ⟨q, hq, hqp⟩ := h.image_eq.superset ⟨hp, h.outLevel_nonneg p⟩
    exact h.injective hqp ▸ hq
  refine ⟨W.bordism.contMDiff_outLevel, he, hinj, hde, ?_, fun y h0 ↦ ?_, fun y v hv ↦ ?_,
    W.bordism.outLevel_inFace_neg, W.bordism.outLevel_outFace_pos, ?_,
    fun k q hq ↦ (h.coupon_neg k q hq).ne, fun i s t ht hst ↦ h.crossing i s ht hst,
    fun j hj z ↦ ?_, hsite⟩
  · refine subset_antisymm (range_subset_iff.2 h.outLevel_apply_inFace) fun m hm ↦ ?_
    obtain ⟨y, rfl⟩ := W.bordism.outLevel_eq_zero_iff.1 hm
    exact ⟨ι.symm y, (h.apply_inFace _).trans (by rw [ι.apply_symm_apply])⟩
  · obtain ⟨v, hv, -⟩ := h.exists_inward y
    rw [show (Φ ∘ C.bordism.inFace) y = Φ (C.bordism.inFace y) from rfl] at h0
    rw [h0] at hv
    exact lt_irrefl _ hv
  · obtain ⟨v₀, hv₀, ho, -⟩ := h.exists_inward y
    refine SphereHandle.preservesOrientation_coprod_of_pos (hde y) (fun u ↦ ?_) hv₀ hv ho
    have hc := differential_comp (W.bordism.contMDiff_outLevel.mdifferentiableAt (by simp))
      ((he y).mdifferentiableAt (by simp))
    rw [show W.bordism.outLevel ∘ (Φ ∘ C.bordism.inFace) = fun _ ↦ (0 : ℝ) from
      funext h.outLevel_apply_inFace, differential, mfderiv_const] at hc
    exact (DFunLike.congr_fun hc u).symm
  · refine subset_antisymm ?_ ?_
    · rintro m ⟨hm, hm0⟩
      obtain ⟨p, hp, rfl⟩ := h.image_eq.superset ⟨hm, (hm0 : W.bordism.outLevel m = 0).ge⟩
      obtain ⟨y, hy⟩ := W.bordism.outLevel_eq_zero_iff.1 hm0
      have hpy : p = C.bordism.inFace (ι.symm y) := h.injective (by
        rw [h.apply_inFace, ι.apply_symm_apply, hy])
      refine ⟨ι.symm y, by_contra fun hn ↦ C.inFace_notMem_image hn (hpy ▸ hp), ?_⟩
      show Φ _ = Φ p
      rw [hpy]
    · rintro _ ⟨x, hx, rfl⟩
      exact ⟨(hmem _).2 (C.image_inter_boundary.superset (Or.inl ⟨x, hx, rfl⟩)).1,
        h.outLevel_apply_inFace x⟩
  · let k : C(C.Complement, W.Complement) := ⟨fun p ↦ ⟨Φ p.1, fun hp ↦ p.2 ((hmem _).1 hp)⟩,
      (h.contMDiff.continuous.comp continuous_subtype_val).subtype_mk _⟩
    have hkm : MapsTo k (Subtype.val ⁻¹' C.basePoints)
        (Subtype.val ⁻¹' (W.basePoints ∪ (Φ ∘ C.bordism.inFace) '' range T.basePoint)) :=
      fun p hp ↦ hbase ⟨p.1, hp, rfl⟩
    have hjk : j = k.comp C.inPunctured := ContinuousMap.ext fun y ↦ Subtype.ext (hj y)
    have hhom : RelativeCohomologyOne.toHomologyHom c =
        RelativeCohomologyOne.toHomologyHom W.omega := AddMonoidHom.ext fun a ↦ by
      rw [← hc, RelativeCohomologyOne.toHomologyHom_map, singularHomologyMap_id]
    rw [hjk, singularHomologyMap_comp, ← hhom, ← RelativeCohomologyOne.toHomologyHom_map k hkm,
      hk k hkm fun _ ↦ rfl, ← RelativeCohomologyOne.toHomologyHom_map C.inPunctured
        C.mapsTo_inPunctured, C.map_inPunctured_omega]

/-- With a class that restricts to that of the piece, and an admissible part below, `W` is a
composite of some cobordism and the piece. -/
theorem exists_isComposite (hιb : ι '' range T.basePoint = range S.basePoint)
    (hsite : ∀ x, W.bordism.outLevel x ≤ 0 →
      Disjoint (connectedComponentIn {p | W.bordism.outLevel p ≤ 0} x) W.bordism.inBoundary →
      (∃ s, CategoryTheory.Projective (W.graph.strandColour s) ∧ ∃ t ∈ W.graph.domain s,
        W.graph.curve s t ∈ connectedComponentIn {p | W.bordism.outLevel p ≤ 0} x) ∨
      ∃ γ : C(Circle, W.Complement),
        (∀ w, (γ w : W.Carrier) ∈ connectedComponentIn {p | W.bordism.outLevel p ≤ 0} x) ∧
          ∀ m : ℤ, RelativeCohomologyOne.toHomologyHom W.omega (loopHomologyClass γ) ≠
            QuotientAddGroup.mk (m : ℂ))
    {c : W.LevelClass T fun x ↦ cylinderPart W.bordism.outCollar (ι x, 0)}
    (hc : RelativeCohomologyOne.map (ContinuousMap.id _) (W.mapsTo_levelBasePoints _) c = W.omega)
    (hk : ∀ (k : C(C.Complement, W.Complement)) (hk : MapsTo k (Subtype.val ⁻¹' C.basePoints)
      (Subtype.val ⁻¹' (W.basePoints ∪
        (fun x ↦ cylinderPart W.bordism.outCollar (ι x, 0)) '' range T.basePoint))),
      (∀ p, (k p : W.Carrier) = Φ p) → RelativeCohomologyOne.map k hk c = C.omega) :
    ∃ Wp : DecoratedCobordism R T, IsComposite Wp C W := by
  revert c
  rw [show (fun x ↦ cylinderPart W.bordism.outCollar (ι x, 0)) = Φ ∘ C.bordism.inFace from
    funext fun x ↦ (h.apply_inFace x).symm]
  set e := Φ ∘ C.bordism.inFace
  intro c hc hk
  have hbase : Φ '' C.basePoints ⊆ W.basePoints ∪ e '' range T.basePoint := by
    rintro _ ⟨_, ⟨x, hx, rfl⟩ | ⟨y, hy, rfl⟩, rfl⟩
    exacts [Or.inr ⟨x, hx, rfl⟩, Or.inl (Or.inr ⟨y, hy, (h.apply_outFace y).symm⟩)]
  have hs := h.isSplit hsite hc hk hbase
  obtain ⟨Wp, N, j₁, j₂, -, -, hW', -, hW₀, -, hW₁⟩ := hs.exists_isGluing_of_class hc
  let w : ℤ := W.weight - C.weight + maslovIndex T.surface.cupForm
    (Wp.bordism.pushLagrangian R.lagrangian) T.lagrangian (C.bordism.pullLagrangian S.lagrangian)
  refine ⟨{ Wp with weight := w }, _, C, W, isDiffeomorphic_refl _,
    isDiffeomorphic_refl _, isDiffeomorphic_refl _, ?_, j₁, Φ,
    ⟨hW'.contMDiff, hW'.injective, fun p ↦ (hW'.bijective_differential p).1,
      hW'.isOrientationPreserving⟩,
    ⟨h.contMDiff, h.injective, fun p ↦ (h.bijective_differential p).1, h.isOrientationPreserving⟩,
    ?_, ?_, hW₀, hW₁, h.apply_outFace, ?_, ?_, ?_, ?_⟩
  · show W.weight = w + C.weight - _
    simp only [w]
    ring
  · rw [hW'.range_eq, h.range_eq]
    exact eq_univ_of_forall fun x ↦ le_total (W.bordism.outLevel x) 0
  · rw [hW'.range_eq, h.range_eq]
    ext m
    constructor
    · rintro ⟨hm, hm'⟩
      obtain ⟨y, rfl⟩ := hs.range_param.superset (le_antisymm hm hm' : W.bordism.outLevel m = 0)
      exact ⟨_, ⟨y, rfl⟩, hW₀ y⟩
    · rintro ⟨_, ⟨y, rfl⟩, rfl⟩
      have h0 : W.bordism.outLevel (j₁ (Wp.bordism.outFace y)) = 0 := by
        rw [hW₀]; exact h.outLevel_apply_inFace y
      exact ⟨h0.le, h0.ge⟩
  · rw [hW'.image_eq, h.image_eq, ← inter_union_distrib_left,
      show ({x | W.bordism.outLevel x ≤ 0} ∪ {x | 0 ≤ W.bordism.outLevel x} : Set W.Carrier) = univ
        from eq_univ_of_forall fun x ↦ le_total (W.bordism.outLevel x) 0, inter_univ]
  · have hempty : C.graph.couponsAlong Φ = ∅ := by
      have : IsEmpty (Fin C.graph.numCoupons) := range_eq_empty_iff.1 h.couponsAlong_eq
      exact range_eq_empty _
    show W.graph.couponsAlong id = Wp.graph.couponsAlong j₁ ∪ C.graph.couponsAlong Φ
    rw [hempty, union_empty, hW'.couponsAlong_eq]
    refine subset_antisymm (fun q hq ↦ ⟨hq, ?_⟩) fun q hq ↦ hq.1
    obtain ⟨k, rfl⟩ := hq
    rintro _ ⟨u, rfl⟩
    exact (h.coupon_neg k u.1 u.2).le
  · show _ = Wp.graph.strandsAlong (collarModel 2) j₁ univ ∪
      C.graph.strandsAlong (collarModel 2) Φ univ
    rw [hW'.strandsAlong_eq, h.strandsAlong_eq, ← EmbeddedRibbonGraph.strandsAlong_union,
      show ({x | W.bordism.outLevel x ≤ 0} ∪ {x | 0 ≤ W.bordism.outLevel x} : Set W.Carrier) = univ
        from eq_univ_of_forall fun x ↦ le_total (W.bordism.outLevel x) 0]
  · have hset : j₁ '' (Wp.bordism.outFace '' range T.basePoint) = e '' range T.basePoint :=
      (image_image _ _ _).trans (image_congr fun y _ ↦ hW₀ y)
    suffices key : ∀ s : Set W.Carrier, s = e '' range T.basePoint →
        ∃ c : RelativeCohomologyOne W.Complement (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
          (Subtype.val ⁻¹' (W.basePoints ∪ s)),
        (∃ f h', (∀ p : Wp.Complement, (f p : W.Carrier) = j₁ p.1) ∧
          RelativeCohomologyOne.map (s := Subtype.val ⁻¹' Wp.basePoints) f h' c = Wp.omega) ∧
        (∃ f h', (∀ p : C.Complement, (f p : W.Carrier) = Φ p.1) ∧
          RelativeCohomologyOne.map (s := Subtype.val ⁻¹' C.basePoints) f h' c = C.omega) ∧
        RelativeCohomologyOne.map (ContinuousMap.id _)
          (fun _ h' ↦ Or.inl h' : MapsTo (ContinuousMap.id W.Complement)
            (Subtype.val ⁻¹' W.basePoints) _) c = W.omega from key _ hset
    rintro _ rfl
    have hmem₁ : ∀ p : Wp.Complement, j₁ p.1 ∉ W.graph.image := fun p hp ↦ p.2 <| by
      obtain ⟨q, hq, hqp⟩ := hW'.image_eq.superset ⟨hp, hW'.range_eq.subset ⟨p.1, rfl⟩⟩
      exact hW'.injective hqp ▸ hq
    have hmem₂ : ∀ p : C.Complement, Φ p.1 ∉ W.graph.image := fun p hp ↦ p.2 <| by
      obtain ⟨q, hq, hqp⟩ := h.image_eq.superset ⟨hp, h.range_eq.subset ⟨p.1, rfl⟩⟩
      exact h.injective hqp ▸ hq
    refine ⟨c, ⟨⟨fun p ↦ ⟨j₁ p.1, hmem₁ p⟩,
        (hW'.contMDiff.continuous.comp continuous_subtype_val).subtype_mk _⟩, ?_, fun _ ↦ rfl,
        hW'.omega_eq _ _ fun _ ↦ rfl⟩,
      ⟨⟨fun p ↦ ⟨Φ p.1, hmem₂ p⟩,
        (h.contMDiff.continuous.comp continuous_subtype_val).subtype_mk _⟩,
        fun p hp ↦ hbase ⟨p.1, hp, rfl⟩, fun _ ↦ rfl, hk _ _ fun _ ↦ rfl⟩, hc⟩
    rintro p (⟨x, hx, hxp⟩ | ⟨y, hy, hyp⟩)
    · exact Or.inl (Or.inl ⟨x, hx, (hW₁ x).symm.trans (congrArg j₁ hxp)⟩)
    · exact Or.inr ⟨y, hy, (hW₀ y).symm.trans (congrArg j₁ hyp)⟩

end IsCollarPiece

end Canon.DecoratedCobordism

end
