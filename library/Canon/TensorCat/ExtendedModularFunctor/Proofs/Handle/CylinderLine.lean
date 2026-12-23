/-
The identity cylinder of a decorated model as a map from the product with the line.
-/
import Canon.Lemmas.Bordism.CylinderRecognition
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Handle.Rod

/-!
# The lines of a cylinder

An identity cylinder over a model is the image of the product with the segment by a map which is
the two collars near the ends, read at their own depths, and is regular over the discs between.
In its coordinates the graph is the straight ribbons over the marked points.

## Main definitions

* `BordismPresentation.ModularFunctor.IsCylinderLine Z N c`: `c` is such a map.

## Main results

* `BordismPresentation.ModularFunctor.exists_isCylinderLine`.
-/

open scoped Manifold ContDiff Topology
open BordismB BordismB.ParametrizedSurface CategoryTheory MonoidalCategory DGGPR
open RibbonGraphB Metric Set Filter Manifold

noncomputable section

universe v u

namespace BordismPresentation.ModularFunctor

variable {R : ParametrizedSurface}

/-- The map `c` shows `N` as a product of the model `Z` with the segment, the collars at the
ends. -/
structure IsCylinderLine (Z : SmoothModel R) (N : BordismB Z.surface Z.surface)
    (c : Z.surface.carrier × ℝ → N.carrier) : Prop where
  /-- It is continuous. -/
  continuous : Continuous c
  /-- It is injective on the product with the segment. -/
  injOn : InjOn c (univ ×ˢ Icc 0 1)
  /-- It is onto. -/
  surjOn : SurjOn c (univ ×ˢ Icc 0 1) univ
  /-- Near the bottom it is the incoming collar. -/
  eq_inCollar : ∃ δ > (0 : ℝ), ∀ z, ∀ t ∈ Ico 0 δ, c (z, t) = N.inCollar (halfLineMk t, z)
  /-- Near the top it is the outgoing collar. -/
  eq_outCollar : ∃ δ > (0 : ℝ), ∀ z, ∀ t ∈ Ico 0 δ, c (z, 1 - t) = N.outCollar (halfLineMk t, z)
  /-- It is regular over the discs. -/
  regular : ∀ i, ∀ p ∈ ball (0 : ℂ) (1 / 2) ×ˢ Ioo (0 : ℝ) 1,
    IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℝ) (𝓡∂ (2 + 1)) ∞ (discCoord Z i c) p

namespace IsCylinderLine

variable {Z : SmoothModel R} {N : BordismB Z.surface Z.surface}
  {c : Z.surface.carrier × ℝ → N.carrier} (h : IsCylinderLine Z N c)

include h

/-- The bottom is the incoming end. -/
theorem bottom (z : Z.surface.carrier) : c (z, 0) = N.inEnd z := by
  obtain ⟨δ, hδ, hin⟩ := h.eq_inCollar
  exact hin z 0 ⟨le_rfl, hδ⟩

/-- The top is the outgoing end. -/
theorem top (z : Z.surface.carrier) : c (z, 1) = N.outEnd z := by
  obtain ⟨δ, hδ, hout⟩ := h.eq_outCollar
  exact (by simpa using hout z 0 ⟨le_rfl, hδ⟩ : c (z, 1) = N.outCollar (halfLineMk 0, z))

end IsCylinderLine

/-- The product of the disc of a circle with the height is regular inside the cylinder. -/
theorem isLocalDiffeomorphAt_projIcc_disc (Z : SmoothModel R) (i : R.index) {Λ : ℝ ≃ₘ^∞⟮𝓘(ℝ),
    𝓘(ℝ)⟯ ℝ} {p : ℂ × ℝ} (hp : p.1 ∈ ball (0 : ℂ) (1 / 2))
    (hΛ : ∀ t, t ∈ Ioo (0 : ℝ) 1 ↔ Λ t ∈ Ioo (0 : ℝ) 1) (ht : p.2 ∈ Ioo (0 : ℝ) 1) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℝ) ((𝓡∂ 1).prod (𝓡 2)) ∞
      (fun w : ℂ × ℝ => (projIcc (0 : ℝ) 1 zero_le_one (Λ w.2), Z.disc i w.1)) p := by
  have h₁ : IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℝ) (𝓘(ℝ, ℝ).prod (𝓡 2)) ∞
      (fun w : ℂ × ℝ => (w.2, Z.disc i w.1)) p := by
    have hd := ((Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞).isLocalDiffeomorph p.2).prodMap
      (Z.isLocalDiffeomorphAt_disc i hp)
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at hd
    exact IsLocalDiffeomorphAt.comp (f := fun w : ℂ × ℝ => (w.2, w.1))
      (𝓘(ℝ, ℝ).prod (𝓡 2)) (ℝ × Z.surface.carrier)
      ((ContinuousLinearEquiv.prodComm ℝ ℂ ℝ).toDiffeomorph.isLocalDiffeomorph p) hd
  have h₂ := isRealCoord_real.isLocalDiffeomorphAt_prod (I := 𝓡 2) (N := Z.surface.carrier)
    (isRealCoord_Icc (a := (0 : ℝ)) (b := 1)) (U := Ioo 0 1) (V := Ioo 0 1) isOpen_Ioo isOpen_Ioo
    (φ := Λ) (ψ := Λ.symm) Λ.contMDiff_toFun.contDiff.contDiffOn
    Λ.symm.contMDiff_toFun.contDiff.contDiffOn
    (fun t ht _ => ⟨(hΛ t).1 ht, Ioo_subset_Icc_self ((hΛ t).1 ht)⟩)
    (fun s hs _ => ⟨(hΛ _).2 (by rwa [Λ.apply_symm_apply]), trivial⟩)
    (fun t _ _ => Λ.symm_apply_apply t) (fun s _ _ => Λ.apply_symm_apply s)
    (p := (p.2, Z.disc i p.1)) ht
  exact IsLocalDiffeomorphAt.comp (f := fun w : ℂ × ℝ => (w.2, Z.disc i w.1))
    ((𝓡∂ 1).prod (𝓡 2)) (Icc (0 : ℝ) 1 × Z.surface.carrier) h₁ h₂

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- **An identity cylinder has lines**, and in them its graph is straight. -/
theorem exists_isCylinderLine (Z : SmoothModel R) {m : R.index → C}
    {N : DecoratedCobordism (Z.decorate m) (Z.decorate m)}
    (hN : N.IsMappingCylinder (SurfaceIso.refl (Z.decorate m)).toDiffeomorph) :
    ∃ c, IsCylinderLine Z N.toBordismB c ∧
      N.graph.figure = (⋃ i, rod (discCoord Z i c) (Ioo 0 1) (m i), ∅) := by
  obtain ⟨ψ, ⟨-, ε, hε, hin, hout⟩, hfig, -⟩ := hN
  obtain ⟨Λ, hmono, ⟨η, hη, hbot⟩, η', hη', htop⟩ := exists_levelReparam (zero_lt_one' ℝ)
  have h0 : Λ 0 = 0 := by
    simpa [BordismB.collarProfile_zero] using hbot 0 le_rfl hη
  have h1 : Λ 1 = 1 := by
    simpa [BordismB.collarProfile_zero] using htop 0 le_rfl hη'
  have hIoo : ∀ t, t ∈ Ioo (0 : ℝ) 1 ↔ Λ t ∈ Ioo (0 : ℝ) 1 := fun t => by
    simp only [mem_Ioo]
    conv_rhs => rw [← h0, ← h1, hmono.lt_iff_lt, hmono.lt_iff_lt]
  have hIcc : ∀ t, t ∈ Icc (0 : ℝ) 1 ↔ Λ t ∈ Icc (0 : ℝ) 1 := fun t => by
    simp only [mem_Icc]
    conv_rhs => rw [← h0, ← h1, hmono.le_iff_le, hmono.le_iff_le]
  set c : Z.surface.carrier × ℝ → N.toBordismB.carrier :=
    fun p => ψ.symm (projIcc (0 : ℝ) 1 zero_le_one (Λ p.2), p.1) with hc
  have hc' : IsCylinderLine Z N.toBordismB c := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact ψ.symm.continuous.comp
        ((continuous_projIcc.comp (Λ.continuous.comp continuous_snd)).prodMk continuous_fst)
    · rintro ⟨z, t⟩ ⟨-, ht⟩ ⟨z', t'⟩ ⟨-, ht'⟩ e
      obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 (ψ.symm.injective e)
      simp only [projIcc_of_mem zero_le_one ((hIcc t).1 ht),
        projIcc_of_mem zero_le_one ((hIcc t').1 ht'),
        Subtype.mk.injEq] at e₁
      exact Prod.ext e₂ (Λ.injective e₁)
    · intro w _
      refine ⟨((ψ w).2, Λ.symm (ψ w).1), ⟨trivial, (hIcc _).2 ?_⟩, ?_⟩
      · rw [Λ.apply_symm_apply]
        exact (ψ w).1.2
      · simp [hc]
    · refine ⟨min (min η ε) 1, by positivity, fun z t ht => ?_⟩
      obtain ⟨⟨h₁, h₂⟩, h₃⟩ : (t < η ∧ t < ε) ∧ t < 1 := by simpa [lt_min_iff] using ht.2
      have hu : (halfLineMk t).1 0 = t := halfLineCoord_mk_of_nonneg ht.1
      obtain ⟨e₁, e₂⟩ := hin (halfLineMk t, z) (hu.trans_lt h₂)
      have e₃ : Λ t = collarProfile t := by simpa using hbot t ht.1 h₁
      refine ψ.injective ((ψ.apply_symm_apply _).trans (Prod.ext (Subtype.ext ?_) e₂.symm))
      refine (congrArg Subtype.val (projIcc_of_mem zero_le_one ((hIcc t).1 ⟨ht.1, h₃.le⟩))).trans
        ((e₃.trans ?_).trans e₁.symm)
      rw [hu]
      rfl
    · refine ⟨min (min η' ε) 1, by positivity, fun z t ht => ?_⟩
      obtain ⟨⟨h₁, h₂⟩, h₃⟩ : (t < η' ∧ t < ε) ∧ t < 1 := by simpa [lt_min_iff] using ht.2
      have hu : (halfLineMk t).1 0 = t := halfLineCoord_mk_of_nonneg ht.1
      obtain ⟨e₁, e₂⟩ := hout (halfLineMk t, z) (hu.trans_lt h₂)
      refine ψ.injective ((ψ.apply_symm_apply _).trans (Prod.ext (Subtype.ext ?_) e₂.symm))
      refine (congrArg Subtype.val
        (projIcc_of_mem zero_le_one ((hIcc _).1 ⟨by linarith, by linarith [ht.1]⟩))).trans
        (((htop t ht.1 h₁).trans ?_).trans e₁.symm)
      rw [hu]
      rfl
    · rintro i p ⟨hp, ht⟩
      exact IsLocalDiffeomorphAt.comp (f := fun w : ℂ × ℝ =>
        (projIcc (0 : ℝ) 1 zero_le_one (Λ w.2), Z.disc i w.1)) (𝓡∂ (2 + 1))
        N.toBordismB.carrier (isLocalDiffeomorphAt_projIcc_disc Z i hp hIoo ht)
        (ψ.symm.isLocalDiffeomorph _)
  refine ⟨c, hc', ?_⟩
  -- the same with the heights of the cylinder
  set c₀ : Z.surface.carrier × ℝ → N.toBordismB.carrier :=
    fun p => ψ.symm (projIcc (0 : ℝ) 1 zero_le_one p.2, p.1)
  have hd₀ : ∀ i, ∀ t ∈ Ioo (0 : ℝ) 1,
      MDifferentiableAt 𝓘(ℝ, ℂ × ℝ) (𝓡∂ (2 + 1)) (discCoord Z i c₀) (0, t) := fun i t ht =>
    (ψ.symm.mdifferentiable (by simp) _).comp ((0 : ℂ), t)
      ((isLocalDiffeomorphAt_projIcc_disc Z i (Λ := Diffeomorph.refl 𝓘(ℝ) ℝ ∞)
        (mem_ball_self (by norm_num)) (fun _ => Iff.rfl) ht).mdifferentiableAt (by simp))
  have hd : ∀ i, ∀ t ∈ Ioo (0 : ℝ) 1,
      MDifferentiableAt 𝓘(ℝ, ℂ × ℝ) (𝓡∂ (2 + 1)) (discCoord Z i c) (0, t) := fun i t ht =>
    (hc'.regular i (0, t) ⟨mem_ball_self (by norm_num), ht⟩).mdifferentiableAt (by simp)
  have hrod : ∀ i, rod (discCoord Z i c) (Ioo 0 1) (m i) =
      rod (discCoord Z i c₀) (Ioo 0 1) (m i) := fun i => by
    have himg : Λ '' Ioo (0 : ℝ) 1 = Ioo 0 1 := by
      ext s
      exact ⟨fun ⟨t, ht, e⟩ => e ▸ (hIoo t).1 ht, fun hs =>
        ⟨Λ.symm s, (hIoo _).2 (by rwa [Λ.apply_symm_apply]), Λ.apply_symm_apply s⟩⟩
    conv_rhs => rw [← himg]
    refine rod_comp (fun t ht => hd i t ht) (fun t ht => hd₀ i _ ((hIoo t).1 ht))
      (fun t _ => ⟨deriv Λ t, ?_, (Λ.contMDiff_toFun.contDiff.differentiable (by simp)
        t).hasDerivAt⟩) fun t _ => Eventually.of_forall fun p => rfl
    refine lt_of_le_of_ne hmono.monotone.deriv_nonneg (Ne.symm fun e => one_ne_zero (α := ℝ) ?_)
    have h := ((Λ.symm.contMDiff_toFun.contDiff.differentiable (by simp) (Λ t)).hasDerivAt.comp t
      (Λ.contMDiff_toFun.contDiff.differentiable (by simp) t).hasDerivAt).unique
      ((hasDerivAt_id t).congr_of_eventuallyEq (Eventually.of_forall Λ.symm_apply_apply))
    rw [← h]
    exact mul_eq_zero_of_right _ e
  rw [iUnion_congr hrod, hfig]
  refine Prod.ext ?_ rfl
  have h := verticalPart_marks Z c₀ univ m (Ioo 0 1) fun i _ t ht => hd₀ i t ht
  simp only [mem_univ, iUnion_true, image_univ] at h
  exact h

end BordismPresentation.ModularFunctor

end
