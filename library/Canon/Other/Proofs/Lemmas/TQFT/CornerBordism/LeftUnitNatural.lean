import Canon.Other.Proofs.Lemmas.TQFT.CornerBordism.Bicollar
import Canon.Other.Proofs.Lemmas.TQFT.CornerBordism.ShrunkUnit
import Canon.Other.Proofs.TQFT.CornerBordism.Category

/-!
# The left unit is natural

A diffeomorphism relative to the boundary which moves points only along the lines of a collar,
below some height, has the mapping cylinder of the identity. Hence the absorptions of the identity
cylinder into a collar and into a shrunk collar give the same morphism, and the left unit is
natural in bordisms with corners.
-/

open scoped Manifold ContDiff Topology
open Set Filter Topology Function CategoryTheory

noncomputable section

namespace Canon

open Canon.Manifold

/-- The line is the open half-line, by the exponential. -/
theorem Manifold.isLocalDiffeomorph_halfLineMk_exp :
    IsLocalDiffeomorph 𝓘(ℝ) (𝓡∂ 1) ∞ fun t ↦ halfLineMk (Real.exp t) := fun t ↦
  ⟨{ toFun := fun t ↦ halfLineMk (Real.exp t)
     invFun := fun x ↦ Real.log (halfLineCoord x)
     source := univ
     target := {x | 0 < halfLineCoord x}
     map_source' := fun t _ ↦ by simp [(Real.exp_pos t).le, Real.exp_pos]
     map_target' := fun _ _ ↦ mem_univ _
     left_inv' := fun t _ ↦ by simp [(Real.exp_pos t).le]
     right_inv' := fun x (hx : 0 < halfLineCoord x) ↦ by
       simp only [Real.exp_log hx, halfLineMk_coord]
     open_source := isOpen_univ
     open_target := isOpen_Ioi.preimage continuous_halfLineCoord
     contMDiffOn_toFun :=
       contMDiffOn_halfLineMk.comp Real.contDiff_exp.contMDiff.contMDiffOn
         fun t _ ↦ (Real.exp_pos t).le
     contMDiffOn_invFun := Real.contDiffOn_log.contMDiffOn.comp
       contMDiff_halfLineCoord.contMDiffOn fun _ hx ↦ ne_of_gt hx }, mem_univ _, fun _ _ ↦ rfl⟩

variable {d : ℕ} {X Y : ClosedOrientedManifold d}

namespace CornerBordism

/-- A diffeomorphism relative to the boundary which is the identity above some height of a collar
`c` and near its zero section, and keeps the lines of `c`, has a mapping cylinder equivalent to the
identity. -/
theorem isEquivalent_mappingCylinder_refl_of_collarLines {W : Bordism X Y} (θ : Bordism.Iso W W)
    {Z : ClosedOrientedManifold d} {c : Z.Collar → W.carrier} (hinj : Injective c)
    (hc : IsLocalDiffeomorph (collarModel d) (collarModel d) ∞ c)
    (hgerm : ∀ z, θ.toDiffeomorph ∘ c =ᶠ[𝓝 (z, 0)] c) {A : ℝ}
    (hfix : ∀ w ∉ c '' {p | halfLineCoord p.2 ≤ A}, θ.toDiffeomorph w = w)
    (hfib : ∀ p, ∃ r, c (p.1, r) = θ.toDiffeomorph (c p)) :
    IsEquivalent (mappingCylinder_o θ) (refl W) := by
  obtain ⟨ε, hε, hlow⟩ := exists_height_of_eventually
    (P := fun p ↦ θ.toDiffeomorph (c p) = c p) hgerm
  set σ : Z.carrier × ℝ → W.carrier := c ∘ Prod.map id fun t ↦ halfLineMk (Real.exp t)
  have hσinj : Injective σ := hinj.comp (injective_id.prodMap fun s t h ↦ by
    have := congrArg halfLineCoord h
    simp only [halfLineCoord_mk, max_eq_left (Real.exp_pos _).le] at this
    exact Real.exp_injective this)
  have hσ : IsLocalDiffeomorph ((𝓡 d).prod 𝓘(ℝ)) (collarModel d) ∞ σ :=
    hc.comp ((Diffeomorph.refl (𝓡 d) Z.carrier ∞).isLocalDiffeomorph.prodMap
      isLocalDiffeomorph_halfLineMk_exp)
  refine isEquivalent_mappingCylinder_refl_of_bicollar θ hσinj hσ
    (a := |Real.log ε| + |Real.log (max A 1)|) (fun w hw ↦ ?_) fun z t ↦ ?_
  · by_cases hw' : w ∈ c '' {p | halfLineCoord p.2 ≤ A}
    · obtain ⟨⟨z, r⟩, hr, rfl⟩ := hw'
      by_contra hne
      have hεr : ε ≤ halfLineCoord r := not_lt.1 fun h ↦ hne (hlow z r h)
      have h₁ : Real.log ε ≤ Real.log (halfLineCoord r) := Real.log_le_log hε hεr
      have h₂ : Real.log (halfLineCoord r) ≤ Real.log (max A 1) :=
        Real.log_le_log (hε.trans_le hεr)
          ((show halfLineCoord r ≤ A from hr).trans (le_max_left A 1))
      refine hw ⟨(z, Real.log (halfLineCoord r)), ⟨mem_univ _, ?_, ?_⟩, ?_⟩
      · linarith [neg_abs_le (Real.log ε), abs_nonneg (Real.log (max A 1))]
      · linarith [le_abs_self (Real.log (max A 1)), abs_nonneg (Real.log ε)]
      · simp [σ, Real.exp_log (hε.trans_le hεr)]
    · exact hfix w hw'
  · obtain ⟨r, hr⟩ := hfib (z, halfLineMk (Real.exp t))
    have hpos : 0 < halfLineCoord r := (halfLineCoord_nonneg r).lt_of_ne fun h ↦ by
      obtain rfl : r = 0 := halfLineCoord_eq_zero.1 h.symm
      have h0 : θ.toDiffeomorph (c (z, 0)) = c (z, 0) := (hgerm z).self_of_nhds
      have := (Prod.ext_iff.1 (hinj (θ.toDiffeomorph.injective (h0.trans hr)))).2
      exact (Real.exp_pos t).ne (by simpa [(Real.exp_pos t).le] using congrArg halfLineCoord this)
    exact ⟨Real.log (halfLineCoord r), by
      show θ.toDiffeomorph (c (z, halfLineMk (Real.exp t))) = _
      rw [← hr]; simp [σ, Real.exp_log hpos]⟩

end CornerBordism

namespace Bordism.Iso

open CornerBordism

/-- The absorptions of the identity cylinder into the collar and into the shrunk collar give the
same morphism. -/
theorem toCategoryIso_shrunkAbsorb (W : Bordism X Y) {δ : ℝ} (hδ : 0 < δ) :
    (shrunkAbsorb W hδ).toCategoryIso.hom = (leftUnit W).toCategoryIso.inv := by
  rw [← Iso.comp_hom_eq_id, ← toCategoryIso_trans, ← toCategoryIso_refl]
  exact homMk_sound <| isEquivalent_mappingCylinder_refl_of_collarLines _
    W.isOpenEmbedding_inCollar.injective W.isLocalDiffeomorph_inCollar
    (fun x ↦ ((shrunkAbsorb W hδ).trans (leftUnit W)).inCollar_eq x)
    (A := max 5 δ) (fun _ hw ↦ shrunkAbsorb_trans_leftUnit_of_notMem W hδ hw)
    (exists_shrunkAbsorb_trans_leftUnit_inCollar W hδ)

/-- The left unit is natural in bordisms with corners. -/
theorem hcompHom_leftUnit {W W' : Bordism X Y} (η : W ⟶ W') :
    hcompHom (𝟙 X.idCylinder) η ≫ (leftUnit W').toCategoryIso.hom =
      (leftUnit W).toCategoryIso.hom ≫ η := by
  obtain ⟨M, rfl⟩ := homMk_surjective η
  obtain ⟨δ, hδ, h⟩ := exists_postcomp_shrunkAbsorb M
  have h := homMk_sound h
  rw [← homMk_comp_hom, ← hom_comp_homMk, toCategoryIso_shrunkAbsorb,
    toCategoryIso_shrunkAbsorb, ← hcompHom_homMk, homMk_refl] at h
  rw [← cancel_epi (leftUnit W).toCategoryIso.inv, ← Category.assoc, ← h, Category.assoc,
    Iso.inv_hom_id, Category.comp_id, Iso.inv_hom_id_assoc]

end Bordism.Iso

end Canon
