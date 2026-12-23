/-
Coordinates of mapping cylinders of the identity which run through the collars.
-/
import Canon.Lemmas.Bordism.CylinderRecognition
import Canon.Lemmas.CGP.CylinderComposition
import Canon.Lemmas.DGGPR.LawsHold.Ribbons
import Canon.Lemmas.Manifold.HalfLineProd

/-!
# Coordinates of an identity cylinder

A cylinder map reads the collars of a mapping cylinder of the identity at the depths
`u / (1 + 2 u)`.  Composed with a diffeomorphism of the heights with these germs at the ends it
gives coordinates `k t x` in which the collars are met at their own depths, as in the space of a
handle.  The vertical ribbons do not see the change of heights.

## Main definitions

* `FarTopology.ConformalBlocks.IsCylinderCoordinates`: coordinates of this kind.

## Main results

* `FarTopology.ConformalBlocks.exists_isCylinderCoordinates`: they exist, with the same figure.
-/

open BordismB CategoryTheory DGGPR MonoidalCategory Set Manifold
open scoped Manifold ContDiff

noncomputable section

universe u

namespace FarTopology.ConformalBlocks

/-- The map `k` shows `N` as the product of `F` with the segment, meeting each collar at its own
depth and regular inside. -/
structure IsCylinderCoordinates {F : ClosedOrientedManifold 2} (N : BordismB F F)
    (k : ℝ → F.carrier → N.carrier) : Prop where
  /-- The coordinates are continuous. -/
  continuous : Continuous (Function.uncurry k)
  /-- They are injective over the segment. -/
  injOn : InjOn (Function.uncurry k) (Icc 0 1 ×ˢ univ)
  /-- They are onto. -/
  surjOn : SurjOn (Function.uncurry k) (Icc 0 1 ×ˢ univ) univ
  /-- They are regular inside. -/
  regular : ∀ t ∈ Ioo (0 : ℝ) 1, ∀ x,
    IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡∂ (2 + 1)) ∞ (Function.uncurry k) (t, x)
  /-- Near the bottom they are the incoming collar. -/
  eq_inCollar : ∃ ε > (0 : ℝ), ∀ t ∈ Ico 0 ε, ∀ x, k t x = N.inCollar (halfLineMk t, x)
  /-- Near the top they are the outgoing collar. -/
  eq_outCollar : ∃ ε > (0 : ℝ), ∀ t ∈ Ico 0 ε, ∀ x, k (1 - t) x = N.outCollar (halfLineMk t, x)

variable {C : Type u} [Category.{0} C] [MonoidalCategory C] [RightRigidCategory C]

/-- **An identity cylinder has coordinates meeting its collars**, and in them its graph is
vertical. -/
theorem exists_isCylinderCoordinates {D : DecoratedSurface C} {N : DecoratedCobordism D D}
    (hN : N.IsMappingCylinder (Diffeomorph.refl (𝓡 2) D.surface.carrier ∞)) :
    ∃ k, IsCylinderCoordinates N.toBordismB k ∧ N.graph.figure = verticalFigure D k := by
  obtain ⟨ψ, ⟨-, ε, hε, hin, hout⟩, hfig, -⟩ := hN
  obtain ⟨Λ, hmono, ⟨η, hη, hbot⟩, η', hη', htop⟩ := exists_levelReparam (zero_lt_one' ℝ)
  have h0 : Λ 0 = 0 := by simpa [BordismB.collarProfile] using hbot 0 le_rfl hη
  have h1 : Λ 1 = 1 := by simpa [BordismB.collarProfile] using htop 0 le_rfl hη'
  have hIoo : ∀ t, t ∈ Ioo (0 : ℝ) 1 ↔ Λ t ∈ Ioo (0 : ℝ) 1 := fun t => by
    simp only [mem_Ioo]
    conv_rhs => rw [← h0, ← h1, hmono.lt_iff_lt, hmono.lt_iff_lt]
  have hIcc : ∀ t, t ∈ Icc (0 : ℝ) 1 ↔ Λ t ∈ Icc (0 : ℝ) 1 := fun t => by
    simp only [mem_Icc]
    conv_rhs => rw [← h0, ← h1, hmono.le_iff_le, hmono.le_iff_le]
  set k : ℝ → D.surface.carrier → N.toBordismB.carrier :=
    fun t x => ψ.symm (projIcc (0 : ℝ) 1 zero_le_one (Λ t), x) with hk
  have hk' : IsCylinderCoordinates N.toBordismB k := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact ψ.symm.continuous.comp
        ((continuous_projIcc.comp (Λ.continuous.comp continuous_fst)).prodMk continuous_snd)
    · rintro ⟨t, x⟩ ⟨ht, -⟩ ⟨t', x'⟩ ⟨ht', -⟩ e
      obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 (ψ.symm.injective e)
      simp only [projIcc_of_mem zero_le_one ((hIcc t).1 ht),
        projIcc_of_mem zero_le_one ((hIcc t').1 ht'), Subtype.mk.injEq] at e₁
      exact Prod.ext (Λ.injective e₁) e₂
    · intro w _
      refine ⟨(Λ.symm (ψ w).1, (ψ w).2), ⟨(hIcc _).2 ?_, trivial⟩, ?_⟩
      · rw [Λ.apply_symm_apply]
        exact (ψ w).1.2
      · simp [hk, Function.uncurry]
    · intro t ht x
      have h := isRealCoord_real.isLocalDiffeomorphAt_prod (I := 𝓡 2) (N := D.surface.carrier)
        (isRealCoord_Icc (a := (0 : ℝ)) (b := 1)) (U := Ioo 0 1) (V := Ioo 0 1) isOpen_Ioo
        isOpen_Ioo (φ := Λ) (ψ := Λ.symm) Λ.contMDiff_toFun.contDiff.contDiffOn
        Λ.symm.contMDiff_toFun.contDiff.contDiffOn
        (fun t ht _ => ⟨(hIoo t).1 ht, Ioo_subset_Icc_self ((hIoo t).1 ht)⟩)
        (fun s hs _ => ⟨(hIoo _).2 (by rwa [Λ.apply_symm_apply]), trivial⟩)
        (fun t _ _ => Λ.symm_apply_apply t) (fun s _ _ => Λ.apply_symm_apply s)
        (p := (t, x)) ht
      exact IsLocalDiffeomorphAt.comp (𝓡∂ (2 + 1)) N.toBordismB.carrier h
        (ψ.symm.isLocalDiffeomorph _)
    · refine ⟨min (min η ε) 1, by positivity, fun t ht x => ?_⟩
      obtain ⟨⟨h₁, h₂⟩, h₃⟩ : (t < η ∧ t < ε) ∧ t < 1 := by simpa [lt_min_iff] using ht.2
      have hu : (halfLineMk t).1 0 = t := halfLineCoord_mk_of_nonneg ht.1
      obtain ⟨e₁, e₂⟩ := hin (halfLineMk t, x) (hu.trans_lt h₂)
      have e₃ : Λ t = collarProfile t := by simpa using hbot t ht.1 h₁
      refine ψ.injective ((ψ.apply_symm_apply _).trans (Prod.ext (Subtype.ext ?_) e₂.symm))
      refine (congrArg Subtype.val (projIcc_of_mem zero_le_one ((hIcc t).1 ⟨ht.1, h₃.le⟩))).trans
        ((e₃.trans ?_).trans e₁.symm)
      rw [hu]
      rfl
    · refine ⟨min (min η' ε) 1, by positivity, fun t ht x => ?_⟩
      obtain ⟨⟨h₁, h₂⟩, h₃⟩ : (t < η' ∧ t < ε) ∧ t < 1 := by simpa [lt_min_iff] using ht.2
      have hu : (halfLineMk t).1 0 = t := halfLineCoord_mk_of_nonneg ht.1
      obtain ⟨e₁, e₂⟩ := hout (halfLineMk t, x) (hu.trans_lt h₂)
      refine ψ.injective ((ψ.apply_symm_apply _).trans (Prod.ext (Subtype.ext ?_) e₂.symm))
      refine (congrArg Subtype.val
        (projIcc_of_mem zero_le_one ((hIcc _).1 ⟨by linarith, by linarith [ht.1]⟩))).trans
        (((htop t ht.1 h₁).trans ?_).trans e₁.symm)
      rw [hu]
      rfl
  refine ⟨k, hk', ?_⟩
  have hd₀ : ∀ t ∈ Ioo (0 : ℝ) 1, ∀ x, MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡∂ (2 + 1))
      (fun q : ℝ × D.surface.carrier => ψ.symm (projIcc (0 : ℝ) 1 zero_le_one q.1, q.2)) (t, x) :=
    fun t ht x => (ψ.symm.contMDiff.contMDiffAt.comp (t, x)
      (CGP.contMDiffAt_projIcc_prodMk ht x)).mdifferentiableAt (by simp)
  have himg : Λ '' Ioo (0 : ℝ) 1 = Ioo 0 1 := by
    ext s
    exact ⟨fun ⟨t, ht, e⟩ => e ▸ (hIoo t).1 ht, fun hs =>
      ⟨Λ.symm s, (hIoo _).2 (by rwa [Λ.apply_symm_apply]), Λ.apply_symm_apply s⟩⟩
  have key := image_ribbonsOver (Ψ := fun q => k q.1 q.2)
    (Ψ' := fun q : ℝ × D.surface.carrier => ψ.symm (projIcc (0 : ℝ) 1 zero_le_one q.1, q.2))
    (P := D.marks) (I := Ioo (0 : ℝ) 1) (j := id) (f := Λ)
    (fun _ _ _ _ => mdifferentiableAt_id)
    (fun t ht x => (hk'.regular t ht x).mdifferentiableAt (by simp))
    (fun t ht x => hd₀ _ ((hIoo t).1 ht) x)
    (fun t _ => ⟨deriv Λ t, ?_, (Λ.contMDiff_toFun.contDiff.differentiable (by simp)
      t).hasDerivAt⟩) isOpen_Ioo fun _ _ _ => rfl
  · rw [himg, ← verticalFigure_fst D k,
      ← verticalFigure_fst D (fun t x => ψ.symm (projIcc (0 : ℝ) 1 zero_le_one t, x))] at key
    refine hfig.trans (Prod.ext ?_ rfl)
    refine key.symm.trans ?_
    refine (image_congr fun z _ => ?_).trans (image_id _)
    simp only [mfderiv_id, id]
    rfl
  · refine lt_of_le_of_ne hmono.monotone.deriv_nonneg (Ne.symm fun e => one_ne_zero (α := ℝ) ?_)
    have h := ((Λ.symm.contMDiff_toFun.contDiff.differentiable (by simp) (Λ t)).hasDerivAt.comp t
      (Λ.contMDiff_toFun.contDiff.differentiable (by simp) t).hasDerivAt).unique
      ((hasDerivAt_id t).congr_of_eventuallyEq (Filter.Eventually.of_forall Λ.symm_apply_apply))
    rw [← h]
    exact mul_eq_zero_of_right _ e

end FarTopology.ConformalBlocks

end
