import Canon.VolumeConjecture.HyperbolicKnots.Proofs.CornerCount.EdgePoints
import Canon.VolumeConjecture.HyperbolicKnots.Proofs.DiagramOctahedra.Gluing

/-!
# Points on the edges of the octahedra of a diagram

The edges of the tetrahedra at the corners of a diagram carry points of hyperbolic space that the
gluing respects.  This holds at the axes too, even if both ends of an axis are one cusp.

## Main results

* `KashaevVolumeConjecture.DiagramOctahedra.exists_edgePoints`
-/

noncomputable section

open Diagram Knot Hyperbolic Hyperbolic.CompleteStructure
open scoped MatrixGroups OnePoint

namespace KashaevVolumeConjecture.DiagramOctahedra

section Axis

variable {P : PD} {d₀ : P.Dart} {G : Type*} [Group G]

/-- The place of a point on the axis of the crossing at a corner. -/
def axisMove (φ : DehnGroup P d₀ →* G) (d : P.Dart) : G :=
  if (underDart d).2.val < 2 then 1
  else (φ (DehnGroup.meridian P d₀ (P.rotPerm.symm (underDart d))))⁻¹

/-- The gluing respects the places. -/
theorem glue_mul_axisMove (φ : DehnGroup P d₀ →* G) {F : P.Dart × Fin 4} (hF : F.2 = 0 ∨ F.2 = 1) :
    glue φ F * axisMove φ F.1 = axisMove φ (facePair F).1 := by
  have key : ∀ d, P.isOver d = true →
      (φ (DehnGroup.meridian P d₀ d))⁻¹ * axisMove φ d = axisMove φ (P.rot d) := fun d hd => by
    have h1 : P.rotPerm.symm (P.rotPerm.symm d) = P.opp d := by
      rw [← P.opp_opp (P.rotPerm.symm (P.rotPerm.symm d)), ← P.rot_rot (P.rotPerm.symm _),
        rot_rotPerm_symm, rot_rotPerm_symm]
    have h2 : φ (DehnGroup.meridian P d₀ (P.opp d)) = (φ (DehnGroup.meridian P d₀ d))⁻¹ := by
      rw [← map_inv, inv_eq_of_mul_eq_one_right (DehnGroup.of_crossing P d₀ hd), P.rot_rot]
    have h3 : ∀ i : ZMod 4, (i - 1).val < 2 ↔ ¬(i + 1).val < 2 := by decide
    have h4 : (P.rotPerm.symm d).2.val < 2 ↔ ¬(P.rot d).2.val < 2 := h3 d.2
    simp only [axisMove, underDart, hd, PD.isOver_rot_eq_not, cond_true, Bool.not_true,
      cond_false, h1, rotPerm_symm_rot, h2, inv_inv, h4]
    by_cases h : (P.rot d).2.val < 2 <;> simp [h]
  obtain ⟨d, i⟩ := F
  rcases hF with hi | hi
  · obtain rfl : i = 0 := hi
    cases h : P.isOver d
    · have h1 := key (P.rotPerm.symm d) (by rw [isOver_rotPerm_symm, h]; rfl)
      rw [rot_rotPerm_symm, inv_mul_eq_iff_eq_mul] at h1
      simpa [facePair, glue, h, DehnGroup.meridian, rot_rotPerm_symm] using h1.symm
    · rw [glue_zero φ h]
      simpa [facePair, h] using key d h
  · obtain rfl : i = 1 := hi
    have h1 : underDart (facePair (d, 1)).1 = underDart d := by
      cases h : P.isOver d <;>
        simp [facePair, underDart, h, PD.isOver_rot_eq_not, isOver_rotPerm_symm, rotPerm_symm_rot]
    rw [glue, if_neg one_ne_zero, one_mul, axisMove, axisMove, h1]

end Axis

variable {X : Type*} [TopologicalSpace X] {S : CompleteStructure X} {k : ℕ} {m l : Fin k → S.Γ}
  {g : Fin k → SL(2, ℂ)} {a b : Fin k → ℂ} {P : PD} {d₀ : P.Dart} {φ : DehnGroup P d₀ →* S.Γ}
  {f : P.Dart → OnePoint ℂ}

/-- **Points on the edges that the gluing respects.** -/
theorem exists_edgePoints (hΓ : S.IsOriented) (h : S.IsCuspCoordinates m l g a b)
    (hpar : ∀ d, IsParabolicFixedPoint S.Γ (f d)) {u v : OnePoint ℂ} :
    letI := infinityAction hΓ
    (∀ d y, φ (DehnGroup.meridian P d₀ d) • y = y ↔ y = f d) →
    (∀ d d', f d ≠ u ∧ f d ≠ φ (DehnGroup.of P d₀ d') • v) →
    ∃ y : P.Dart → Fin 4 → Fin 4 → UpperHalfSpace,
      ∀ F, GluesFace (glue φ F) (vertices φ f u v) y F (facePair F) := by
  let _ := infinityAction hΓ
  intro hf huv
  let o : UpperHalfSpace := UpperHalfSpace.mk 0 1 one_pos
  obtain ⟨η, hη, hη'⟩ := EquivariantChain.exists_equivariant_section (G := S.Γ)
    (X := OnePoint ℂ × OnePoint ℂ) (Y := Option UpperHalfSpace)
    (fun p y => (∀ γ : S.Γ, γ • p = p → γ = 1) → y ≠ none)
    (fun γ p y h hp => by
      have h1 := h fun δ hδ => by
        have h2 := hp (γ * δ * γ⁻¹) (by rw [mul_smul, inv_smul_smul, mul_smul, hδ])
        rwa [mul_inv_eq_one, mul_eq_left] at h2
      obtain ⟨z, rfl⟩ := Option.ne_none_iff_exists'.1 h1
      simp)
    (fun p => by
      by_cases hp : ∀ γ : S.Γ, γ • p = p → γ = 1
      · exact ⟨some o, fun _ => by simp, fun γ hγ => by rw [hp γ hγ, one_smul]⟩
      · exact ⟨none, fun h => (hp h).elim, fun γ _ => rfl⟩)
  classical
  let x := vertices φ f u v
  refine ⟨fun d i j => if i = 2 ∧ j = 3 ∧ x d 2 = x d 3 then axisMove φ d • o else
    (η (x d i, x d j)).getD o, fun F => ⟨(isStrandPoint hf).glue_smul u v F, fun i j hij => ?_⟩⟩
  have hx := (isStrandPoint hf).glue_smul u v F
  have hηx := hη (glue φ F) (x F.1 (F.2.succAbove i), x F.1 (F.2.succAbove j))
  rw [Prod.smul_mk, show glue φ F • x F.1 _ = _ from hx i,
    show glue φ F • x F.1 _ = _ from hx j] at hηx
  beta_reduce
  by_cases hF : F.2 = 0 ∨ F.2 = 1
  · have hF' : (facePair F).2 = F.2 := by
      obtain ⟨d, e⟩ := F
      rcases hF with rfl | rfl <;> rfl
    rw [hF'] at hx hηx ⊢
    by_cases hax : F.2.succAbove i = 2 ∧ F.2.succAbove j = 3 ∧ x F.1 2 = x F.1 3
    · rw [if_pos hax, if_pos, smul_smul, glue_mul_axisMove φ hF]
      refine ⟨hax.1, hax.2.1, ?_⟩
      have h1 := hx i
      have h2 := hx j
      rw [hax.1] at h1
      rw [hax.2.1] at h2
      exact h1.symm.trans ((congrArg (glue φ F • ·) hax.2.2).trans h2)
    · have hax' : ¬(F.2.succAbove i = 2 ∧ F.2.succAbove j = 3 ∧
          x (facePair F).1 2 = x (facePair F).1 3) := fun hax' => hax ⟨hax'.1, hax'.2.1, by
        have h1 := hx i
        have h2 := hx j
        rw [hax'.1] at h1
        rw [hax'.2.1] at h2
        exact smul_left_cancel (glue φ F) (h1.trans (hax'.2.2.trans h2.symm))⟩
      have h2 : ∀ (e : Fin 4) (i j : Fin 3), (e = 0 ∨ e = 1) → i < j → 2 ≤ e.succAbove j ∧
          e.succAbove i < e.succAbove j := by decide
      obtain ⟨hj2, hij'⟩ := h2 F.2 i j hF hij
      have hne : ∀ i' j' : Fin 4, i' < j' → 2 ≤ j' → ¬(i' = 2 ∧ j' = 3 ∧ x F.1 2 = x F.1 3) →
          IsParabolicFixedPoint S.Γ (x F.1 j') ∧ x F.1 i' ≠ x F.1 j' := fun i' j' h1 h2 h3 => by
        fin_cases j'
        · exact absurd h2 (by decide)
        · exact absurd h2 (by decide)
        · refine ⟨hpar _, ?_⟩
          fin_cases i'
          · exact ((huv _ d₀).1).symm
          · exact ((huv _ _).2).symm
          · exact absurd h1 (by decide)
          · exact absurd h1 (by decide)
        · refine ⟨hpar _, ?_⟩
          fin_cases i'
          · exact ((huv _ d₀).1).symm
          · exact ((huv _ _).2).symm
          · exact fun e => h3 ⟨rfl, rfl, e⟩
          · exact absurd h1 (by decide)
      obtain ⟨hp, hne⟩ := hne _ _ hij' hj2 hax
      obtain ⟨z, hz⟩ := Option.ne_none_iff_exists'.1 (hη' (x F.1 (F.2.succAbove i),
        x F.1 (F.2.succAbove j)) fun δ hδ => CornerCount.eq_one_of_smul_eq hΓ h hp hne
          (congrArg Prod.snd hδ) (congrArg Prod.fst hδ))
      rw [if_neg hax, if_neg hax', show η (x (facePair F).1 _, x (facePair F).1 _) = _ from hηx, hz,
        Option.smul_some, Option.getD_some, Option.getD_some]
  · have h2 : ∀ (e : Fin 4) (i j : Fin 3), ¬(e = 0 ∨ e = 1) → i < j →
      ¬(e.succAbove i = 2 ∧ e.succAbove j = 3) := by decide
    have hF' : ¬((facePair F).2 = 0 ∨ (facePair F).2 = 1) := by
      rcases face_cases F with ⟨d, rfl⟩ | ⟨d, rfl⟩ | h | h
      · rw [facePair_front]
        cases h : P.isOver (P.nextCorner d) <;> simp [back, h]
      · rw [facePair_back]
        cases h : P.isOver (P.nextCorner.symm d) <;> simp [front, h]
      · exact absurd (.inl h) hF
      · exact absurd (.inr h) hF
    have hg : glue φ F = 1 := if_neg fun h => hF (.inl h)
    rw [hg, one_smul] at hηx
    rw [if_neg fun h => h2 _ i j hF hij ⟨h.1, h.2.1⟩, if_neg fun h => h2 _ i j hF' hij ⟨h.1, h.2.1⟩,
      hg, one_smul, ← hηx]

end KashaevVolumeConjecture.DiagramOctahedra

end
