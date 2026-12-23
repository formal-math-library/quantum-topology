/-
Tests for splittings of 3-manifolds along tori.
-/
import Canon.Lemmas.Links3.Manifold3.CliffordSplitting
import Canon.Lemmas.Links3.Manifold3.TorusSplitting
import Canon.Published3.Manifold3.TorusSplitting

/-!
# Tests for splittings of 3-manifolds along tori

* A manifold that is not cut is its only piece.
* The Clifford torus splits the 3-sphere into two open solid tori.
* The pieces, the matching of their ends and the gluing maps determine the manifold.
* The pieces of a closed manifold have an even number of ends together, so the 3-sphere is no open
  solid torus with its end glued up.
-/

namespace Published3.TorusEndedManifold.TorusSplitting

open Set Knot.SphereTube
open scoped Manifold ContDiff

universe u v w x y

section General

variable {κ : Type v} {β : Type x} {ι : β → Type w} {M M' : TorusEndedManifold.{u} κ} {σ : Type y}
  {Q : ∀ b, TorusEndedManifold.{u} (ι b)}

/-- **No tori**: a manifold that is not cut has one piece, itself. -/
def uncut (M : TorusEndedManifold.{u} κ) : M.TorusSplitting Empty fun _ : Unit => M where
  side := (Equiv.sumCongr (Equiv.equivOfIsEmpty _ Empty) (Equiv.refl κ)).trans
    ((Equiv.emptySum Empty κ).trans ((Equiv.punitProd κ).symm.trans
      (Equiv.sigmaEquivProd Unit κ).symm))
  gluing := Empty.elim
  incl x := x.2
  isLocalDiffeomorph_incl _ := (Diffeomorph.refl (𝓡 3) M.carrier ∞).isLocalDiffeomorph
  preserves_incl _ x := M.orientation.preservesAt_id x
  surjective_incl y := ⟨⟨(), y⟩, rfl⟩
  incl_end _ _ := rfl
  incl_eq_incl_iff x y := by
    constructor
    · intro h
      exact .inl (Sigma.ext rfl (heq_of_eq h))
    · rintro (rfl | ⟨s, -⟩)
      · rfl
      · exact s.elim

/-- **Gluing is unique**: two manifolds with the same pieces, glued in the same way, are
diffeomorphic. -/
theorem exists_diffeomorph_of_eq (S : TorusSplitting M σ Q) (S' : TorusSplitting M' σ Q)
    (hs : S.side = S'.side) (hg : S.gluing = S'.gluing) :
    ∃ f : M.carrier ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ M'.carrier, M.orientation.Preserves M'.orientation f ∧
      ∀ k p, f (M.torusEnd k p) = M'.torusEnd k p := by
  obtain ⟨f, hf, h⟩ := exists_diffeomorph hs hg
  exact ⟨f, hf, fun k p => by rw [← S.incl_end, h, hs, S'.incl_end]⟩

/-- Every torus has two sides. -/
theorem card_ends [Finite σ] [Finite κ] (S : TorusSplitting M σ Q) :
    Nat.card (Σ b, ι b) = 2 * Nat.card σ + Nat.card κ := by
  rw [← Nat.card_congr S.side, Nat.card_sum, Nat.card_prod, Nat.card_eq_fintype_card (α := Bool),
    Fintype.card_bool, mul_comm]

end General

/-- **The Clifford torus** splits the 3-sphere into two open solid tori. -/
theorem exists_clifford : ∃ S : CliffordSplitting.threeSphere.TorusSplitting Unit
    fun _ : Bool => greatCircleComplement,
    range (fun q => (S.incl (unionEnd _ (S.side (.inl ((), false))) (q, 0))).1) =
      {x : EuclideanSpace ℝ (Fin 4) | x 0 ^ 2 + x 1 ^ 2 = 1 / 2 ∧ x 2 ^ 2 + x 3 ^ 2 = 1 / 2} := by
  have hz (x : EuclideanSpace ℝ (Fin 4)) : x 0 ^ 2 + x 1 ^ 2 = Complex.normSq (zCoord x) := by
    simp [Complex.normSq_apply, zCoord, sq]
  have hw (x : EuclideanSpace ℝ (Fin 4)) : x 2 ^ 2 + x 3 ^ 2 = Complex.normSq (wCoord x) := by
    simp [Complex.normSq_apply, wCoord, sq]
  simp only [hz, hw]
  refine ⟨CliffordSplitting.splitting, Subset.antisymm (range_subset_iff.2 fun q => ?_) ?_⟩
  · refine ⟨(CliffordSplitting.normSq_zCoord_puncture q 0).trans (by norm_num),
      (CliffordSplitting.normSq_wCoord_puncture q 0).trans (by norm_num)⟩
  · rintro x ⟨h1, h2⟩
    have hx : x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := by
      rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Real.sqrt_eq_one, Fin.sum_univ_four]
      have h3 := hz x
      have h4 := hw x
      simp only [Real.norm_eq_abs, sq_abs]
      linarith
    obtain ⟨⟨q, t⟩, h⟩ := CliffordSplitting.exists_puncture (x := ⟨x, hx⟩)
      (fun h => by simp [h] at h1) (fun h => by simp [h] at h2)
    have h3 := CliffordSplitting.normSq_zCoord_puncture q t
    rw [h] at h3
    have h4 : Real.exp (-t) = 1 := by
      have h5 : (1 + Real.exp (-t) ^ 2)⁻¹ = 1 / 2 := h3.symm.trans h1
      rw [inv_eq_iff_eq_inv] at h5
      exact (pow_eq_one_iff_of_nonneg (Real.exp_pos _).le two_ne_zero).1 (by linarith)
    obtain rfl : t = 0 := by simpa using h4
    exact ⟨q, congrArg Subtype.val h⟩

/-- The 3-sphere is not one open solid torus with its end glued up. -/
theorem isEmpty_splitting_solidTorus {σ : Type y} [Finite σ] :
    IsEmpty (CliffordSplitting.threeSphere.TorusSplitting σ
      fun _ : Unit => greatCircleComplement) := by
  refine ⟨fun S => ?_⟩
  have h := S.card_ends
  simp at h
  omega

end Published3.TorusEndedManifold.TorusSplitting
