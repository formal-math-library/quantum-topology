/-
Tests of the orientation of a manifold glued along collars.
-/
import Canon.Published2.CollarGluing.Orientation
import Canon.Published2.CollarGluing.Sanity

/-!
# Tests of the orientation of a manifold glued along collars

* Both inclusions preserve orientation, and this determines the orientation, even if it is asked
  only away from the common piece.
* A differentiable map out of the glued manifold preserves orientation exactly when it does so on
  both pieces.
* The two-sided collar preserves the product orientation of `ℝ × Y`.
* When both collars preserve orientation, no orientation of the glued manifold is preserved by both
  inclusions.
* A half line with the direction towards the end point and a half line with the direction away from
  it are glued to the oriented line.
* For two composable bordisms this is the orientation of their composite in the library.
-/

namespace Published2.CollarGluing.OrientationSanity

noncomputable section

open Set Function Manifold Topology Filter
open scoped ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ E' H'}
  {X X' Y : Type*} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
  [TopologicalSpace X'] [ChartedSpace H X'] [IsManifold I ∞ X']
  [TopologicalSpace Y] [ChartedSpace H' Y] [IsManifold J ∞ Y]
  {c : CollarGluing I J X X' Y} {o : Orientation I X} {o' : Orientation I X'} {oY : Orientation J Y}
  (hl : (BordismB.halfLine.prod oY).Reverses o c.left)
  (hr : (BordismB.halfLine.prod oY).Preserves o' c.right)

/-- The inclusion of the first manifold preserves orientation. -/
theorem preserves_inl : o.Preserves (c.orientation hl hr) c.inl :=
  (c.existsUnique_orientation hl hr).choose_spec.1.1

/-- The inclusion of the second manifold preserves orientation. -/
theorem preserves_inr : o'.Preserves (c.orientation hl hr) c.inr :=
  (c.existsUnique_orientation hl hr).choose_spec.1.2

/-- A differentiable map from the glued manifold to an oriented manifold preserves orientation
exactly when its restrictions to the two manifolds do. -/
theorem preserves_iff {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {G : Type*}
    [TopologicalSpace G] {K : ModelWithCorners ℝ F G} {Z : Type*} [TopologicalSpace Z]
    [ChartedSpace G Z] [IsManifold K 1 Z] {oZ : Orientation K Z} {f : c.Space → Z}
    (hf : MDifferentiable I K f) :
    (c.orientation hl hr).Preserves oZ f ↔
      o.Preserves oZ (f ∘ c.inl) ∧ o'.Preserves oZ (f ∘ c.inr) := by
  have h1 := c.contMDiff_inl.mdifferentiable (by simp)
  have h2 := c.contMDiff_inr.mdifferentiable (by simp)
  refine ⟨fun h => ⟨fun x => (h _).comp (preserves_inl hl hr x) (hf _) (h1 x),
    fun x => (h _).comp (preserves_inr hl hr x) (hf _) (h2 x)⟩, fun ⟨h, h'⟩ p => ?_⟩
  rcases c.exists_inl_or_inr p with ⟨x, rfl⟩ | ⟨x, rfl⟩
  · exact (preserves_inl hl hr x).of_comp_right (h x) (hf _) (h1 x)
  · exact (preserves_inr hl hr x).of_comp_right (h' x) (hf _) (h2 x)

/-- The two-sided collar preserves the product orientation of `ℝ × Y`. -/
theorem preserves_bicollar :
    (lineOrientation.prod oY).Preserves (c.orientation hl hr) c.bicollar := by
  have hb := c.isLocalDiffeomorph_bicollar.mdifferentiable (by simp)
  rintro ⟨s, y⟩
  rcases le_total s 0 with hs | hs
  · have hp : (Prod.map (fun t => -halfLineCoord t) id (halfLineMk (-s), y) : ℝ × Y) = (s, y) := by
      simp [hs]
    have h := (preserves_inl hl hr _).neg_neg.comp (hl (halfLineMk (-s), y))
      (c.contMDiff_inl.mdifferentiable (by simp) _)
      (c.isLocalDiffeomorph_left.mdifferentiable (by simp) _)
    have h' := (preservesAt_neg_halfCylinder oY (halfLineMk (-s), y)).of_comp_right
      (ψ := c.bicollar) (h.congr_of_eventuallyEq (.of_forall c.inl_left)) (hb _)
      (((contMDiff_halfLineCoord (n := 1)).neg.prodMap contMDiff_id).mdifferentiableAt one_ne_zero)
    rw [hp] at h'
    exact Orientation.preservesAt_neg_neg_iff.1 h'
  · have hp : (Prod.map halfLineCoord id (halfLineMk s, y) : ℝ × Y) = (s, y) := by simp [hs]
    have h := (preserves_inr hl hr _).comp (hr (halfLineMk s, y))
      (c.contMDiff_inr.mdifferentiable (by simp) _)
      (c.isLocalDiffeomorph_right.mdifferentiable (by simp) _)
    have h' := (preservesAt_halfCylinder oY (halfLineMk s, y)).of_comp_right (ψ := c.bicollar)
      (h.congr_of_eventuallyEq (.of_forall c.inr_right)) (hb _)
      (((contMDiff_halfLineCoord (n := 1)).prodMap contMDiff_id).mdifferentiableAt one_ne_zero)
    rwa [hp] at h'

/-- When both collars preserve orientation, and `Y` is not empty, no orientation of the glued
manifold is preserved by both inclusions. -/
theorem not_exists_of_preserves [Nonempty Y] (hl' : (BordismB.halfLine.prod oY).Preserves o c.left)
    (hr : (BordismB.halfLine.prod oY).Preserves o' c.right) :
    ¬∃ oS : Orientation I c.Space, o.Preserves oS c.inl ∧ o'.Preserves oS c.inr := by
  rintro ⟨oS, h, h'⟩
  let y : Y := Classical.arbitrary Y
  have hl : (BordismB.halfLine.prod oY).Reverses (-o) c.left := Orientation.reverses_neg_iff.2 hl'
  have h1 : oS.toFun (c.inr (c.right (0, y))) = (c.orientation hl hr).toFun _ :=
    CarriesOrientation.right_unique (E := E) (E' := E) (h' _) (preserves_inr hl hr _)
  have h2 : oS.toFun (c.inl (c.left (0, y))) = -(c.orientation hl hr).toFun _ :=
    CarriesOrientation.right_unique (E := E) (E' := E) (h _) (preserves_inl hl hr _).of_neg_left
  rw [c.inl_left_zero, h1] at h2
  exact Module.Ray.ne_neg_self _ h2

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] in
/-- The points away from the common piece are dense in the glued manifold. -/
theorem dense_off_seam (c : CollarGluing I J X X' Y) :
    Dense (range fun y => c.bicollar (0, y))ᶜ := by
  intro p
  by_cases hp : p ∈ range fun y => c.bicollar (0, y)
  · obtain ⟨y, rfl⟩ := hp
    have hc : Tendsto (fun s : ℝ => c.bicollar (s, y)) (𝓝 0) (𝓝 (c.bicollar (0, y))) :=
      (c.isOpenEmbedding_bicollar.continuous.comp
        (by fun_prop : Continuous fun s : ℝ => (s, y))).tendsto 0
    refine mem_closure_iff_frequently.2 (hc.frequently ((frequently_lt_nhds (0 : ℝ)).mono ?_))
    rintro s hs ⟨y', h⟩
    exact hs.ne' (Prod.mk.inj (c.isOpenEmbedding_bicollar.injective h)).1
  · exact subset_closure hp

/-- The orientation is determined by the two manifolds away from their common piece. -/
theorem eq_orientation {oS : Orientation I c.Space}
    (h : ∀ x ∉ range fun y => c.left (0, y), o.PreservesAt oS c.inl x)
    (h' : ∀ x ∉ range fun y => c.right (0, y), o'.PreservesAt oS c.inr x) :
    oS = c.orientation hl hr := by
  have hd : (range fun y => c.bicollar (0, y))ᶜ ⊆
      {p | oS.toFun p = (c.orientation hl hr).toFun p} := by
    intro p hp
    rcases c.exists_inl_or_inr_or_seam p with ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩ | ⟨y, rfl⟩
    · exact CarriesOrientation.right_unique (E := E) (E' := E) (h x hx) (preserves_inl hl hr x)
    · exact CarriesOrientation.right_unique (E := E) (E' := E) (h' x hx) (preserves_inr hl hr x)
    · exact absurd ⟨y, rfl⟩ hp
  refine Orientation.ext fun p => ?_
  rcases Orientation.toFun_eq_or_eq_neg oS (c.orientation hl hr) p with hp | hp
  · exact hp
  · obtain ⟨q, hq, hq'⟩ := ((mem_closure_iff_frequently.1 (dense_off_seam c p)).and_eventually
      (Orientation.eventually_eq_neg_of_eq_neg hp)).exists
    exact absurd ((hd hq).symm.trans hq') (Module.Ray.ne_neg_self _)

/-- Reversing the orientations of both manifolds reverses that of the glued manifold. -/
theorem orientation_neg (hl' : (BordismB.halfLine.prod (-oY)).Reverses (-o) c.left)
    (hr' : (BordismB.halfLine.prod (-oY)).Preserves (-o') c.right) :
    c.orientation hl' hr' = -c.orientation hl hr :=
  (eq_orientation hl' hr' (fun x _ => (preserves_inl hl hr x).neg_neg)
    fun x _ => (preserves_inr hl hr x).neg_neg).symm

/-! ### The line -/

/-- Two half lines, the first directed towards its end point and the second away from it, are glued
to the line with its standard orientation, of which they are the negative and the positive half. -/
theorem exists_diffeomorph_line :
    ∃ (hl : (BordismB.halfLine.prod (Orientation.euclidean 0)).Reverses (-BordismB.halfLine)
        CollarGluingSanity.halfLines.left)
      (hr : (BordismB.halfLine.prod (Orientation.euclidean 0)).Preserves BordismB.halfLine
        CollarGluingSanity.halfLines.right)
      (D : CollarGluingSanity.halfLines.Space ≃ₘ⟮𝓡∂ 1, 𝓘(ℝ)⟯ ℝ),
      (∀ t, D (CollarGluingSanity.halfLines.inl t) = -halfLineCoord t) ∧
        (∀ t, D (CollarGluingSanity.halfLines.inr t) = halfLineCoord t) ∧
          (CollarGluingSanity.halfLines.orientation hl hr).Preserves lineOrientation D := by
  obtain ⟨D, h, h'⟩ := CollarGluingSanity.exists_diffeomorph_halfLines
  have hf := BordismB.halfLine.preserves_fst_prod_euclidean_zero
  refine ⟨Orientation.reverses_neg_iff.2 hf, hf, D, h, h',
    (preserves_iff _ _ (D.mdifferentiable (by simp))).2 ⟨fun t => ?_, fun t => ?_⟩⟩
  · exact (preservesAt_neg_halfLineCoord t).of_neg_right.congr_of_eventuallyEq
      (.of_forall fun t => (h t).symm)
  · exact (preservesAt_halfLineCoord t).congr_of_eventuallyEq (.of_forall fun t => (h' t).symm)

/-! ### The composite of two bordisms -/

/-- The manifold glued from two composable bordisms is, as an oriented manifold, their composite
`BordismB.glue`. -/
theorem exists_diffeomorph_glue {m : ℕ} {M N P : BordismB.ClosedOrientedManifold m}
    (W₁ : BordismB M N) (W₂ : BordismB N P) :
    ∃ D : (CollarGluingSanity.ofBordisms W₁ W₂).Space ≃ₘ⟮𝓡∂ (m + 1), 𝓡∂ (m + 1)⟯
        (BordismB.glue W₁ W₂).carrier,
      ((CollarGluingSanity.ofBordisms W₁ W₂).orientation W₁.reverses_outCollar
        W₂.preserves_inCollar).Preserves (BordismB.glue W₁ W₂).orientation D := by
  obtain ⟨D, h, h'⟩ := CollarGluingSanity.exists_diffeomorph_glueCarrier W₁ W₂
  let c := CollarGluingSanity.ofBordisms W₁ W₂
  refine ⟨D, fun p => Orientation.preservesAt_of_mem_closure_of_isLocalDiffeomorphAt (n := ∞)
    (by simp) (D.isLocalDiffeomorph p) (closure_mono (fun q hq => ?_) (dense_off_seam c p))⟩
  rcases c.exists_inl_or_inr_or_seam q with ⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩ | ⟨y, rfl⟩
  · refine (preserves_inl W₁.reverses_outCollar W₂.preserves_inCollar w).of_comp_right
      ((BordismB.preservesAt_glueInl W₁ W₂ w ?_).congr_of_eventuallyEq
        (.of_forall fun w => (h w).symm))
      (D.mdifferentiable (by simp) _) (c.contMDiff_inl.mdifferentiable (by simp) _)
    rwa [W₁.image_outCollar_zero, CollarPieces.halfLineMk_zero]
  · refine (preserves_inr W₁.reverses_outCollar W₂.preserves_inCollar w).of_comp_right
      ((BordismB.preservesAt_glueInr W₁ W₂ w ?_).congr_of_eventuallyEq
        (.of_forall fun w => (h' w).symm))
      (D.mdifferentiable (by simp) _) (c.contMDiff_inr.mdifferentiable (by simp) _)
    rwa [W₂.image_inCollar_zero, CollarPieces.halfLineMk_zero]
  · exact absurd ⟨y, rfl⟩ hq

end

end Published2.CollarGluing.OrientationSanity
