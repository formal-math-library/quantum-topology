/-
Tests for mapping cylinders glued to 3-manifolds.
-/
import Canon.Published3.WRT.MappedFilling
import Canon.WRT.MappingClassOperator.Sanity

/-!
# Tests for `Published3.WRT.IsMappedFilling`

* The operators of extended mapping classes are the linear maps that send the vector of `F` to the
  vector of every `F'`.
* If `f` keeps the parametrisations of the banded points there is an `F'` for every `F`: the same
  3-manifold, whose boundary point `f x` is the boundary point `x` of `F`.
* On a surface without points the weights add up.  The tangle of `F` stays in `F'`.
* A half turn of the sphere which turns two intervals round has no `F'`.
-/

noncomputable section

namespace Published3.WRT.MappedFillingSanity

open scoped Manifold ContDiff
open BordismB _root_.WRT

variable {S : ExtendedSurface} {P : BandedPoints S} {F F' : PointFilling P}
  {f : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S.surface.carrier}
  {hf : S.surface.orientation.Preserves S.surface.orientation f} {n : ℤ}

/-- The operator of an extended mapping class sends the vector of `F` to the vector of `F'`. -/
theorem isMappingClassOperator_iff {p : ℕ} {A : ℂˣ}
    {T : PointStateSpace p A P →ₗ[ℂ] PointStateSpace p A P} :
    PointStateSpace.IsMappingClassOperator p A P f hf n T ↔ P.IsPreserved f ∧
      ∀ F F', IsMappedFilling F f hf n F' →
        T (PointStateSpace.mk p A F) = PointStateSpace.mk p A F' := by
  constructor
  · rintro ⟨h, hT⟩
    refine ⟨h, ?_⟩
    rintro F _ ⟨-, X, L, j₁, j₂, hg, hL, rfl⟩
    exact hT F X L.1 L.2 j₁ j₂ hg hL
  · rintro ⟨h, hT⟩
    exact ⟨h, fun F X L hL j₁ j₂ hg hu => hT F _ ⟨h, X, ⟨L, hL⟩, j₁, j₂, hg, hu, rfl⟩⟩

/-- For a diffeomorphism which keeps the parametrisations of the banded points there is an `F'`: it
is the 3-manifold `F` with the boundary point `x` read as `f x`. -/
theorem exists_isMappedFilling (F : PointFilling P)
    (hf : S.surface.orientation.Preserves S.surface.orientation f) (hfP : P.IsCarried P f) (n : ℤ) :
    ∃ (F' : PointFilling P) (φ : F.2.1.toBordismB.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯
      F'.2.1.toBordismB.carrier), IsMappedFilling F f hf n F' ∧
        ∀ t x, φ (F.2.1.toBordismB.outCollar (t, x)) = F'.2.1.toBordismB.outCollar (t, f x) := by
  obtain ⟨j₁, j₂, hg, hu⟩ := F.exists_isGluing_mapped hf hfP n
  exact ⟨F.mapped hf hfP n, Diffeomorph.refl _ _ _, ⟨hfP.isPreserved, (F.mapped hf hfP n).2.1,
    (F.mapped hf hfP n).2.2, j₁, j₂, hg, hfP.slidStrands_eq.symm ▸ hu, rfl⟩, fun t x =>
      congrArg (fun y => F.2.1.toBordismB.outCollar (t, y)) (f.symm_apply_apply x).symm⟩

/-- On a surface without points the weights add up. -/
theorem weight_of_isEmpty [IsEmpty S.surface.carrier] (h : IsMappedFilling F f hf n F') :
    F'.2.1.weight = F.2.1.weight + n := by
  obtain ⟨-, X, L, j₁, j₂, hg, -, rfl⟩ := h
  exact hg.weight_eq_add_of_isEmpty

/-- The tangle of `F` goes into that of `F'` under an injective map. -/
theorem exists_injective_image_subset (h : IsMappedFilling F f hf n F') :
    ∃ j : F.2.1.toBordismB.carrier → F'.2.1.toBordismB.carrier,
      Function.Injective j ∧ j '' F.2.2.1 ⊆ F'.2.2.1 := by
  obtain ⟨-, X, L, j₁, j₂, hg, hL, rfl⟩ := h
  exact ⟨j₁, hg.1.injective_left, hL ▸ Set.subset_union_left⟩

/-- So if `F` has a tangle with a point, `F'` has one too. -/
theorem nonempty_tangle (h : IsMappedFilling F f hf n F') (hF : F.2.2.1.Nonempty) :
    F'.2.2.1.Nonempty := by
  obtain ⟨j, -, hj⟩ := exists_injective_image_subset h
  exact (hF.image j).mono hj

open SpherePoints in
/-- The half turn of the sphere which exchanges the intervals around the poles turns them round, so
it does not preserve them and no 3-manifold has an `F'`. -/
theorem not_isMappedFilling_halfTurn (c : Fin 2 → ℕ) (F F' : PointFilling (points c)) (n : ℤ) :
    ¬ IsMappedFilling F Manifold.spherePoleSwap Manifold.preserves_spherePoleSwap n F' := by
  rintro ⟨⟨σ, -, hint⟩, -⟩
  have h := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v.ofLp 0)
    (show Surface.poleSwap (curve 0 (-1)) = curve (σ (0 : Fin 2)) (-1) from
      congrArg Subtype.val (hint (0 : Fin 2)).2)
  simp [Surface.poleSwap_apply, curve] at h
  have := Real.sin_pos_of_pos_of_lt_pi (x := 1) one_pos (by linarith [Real.pi_gt_three])
  linarith

end Published3.WRT.MappedFillingSanity

end
