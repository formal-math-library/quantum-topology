/-
Tests for standard Heegaard splittings of three-space.
-/
import Canon.Lemmas.Links2.Heegaard.StandardTorusCurves
import Canon.Lemmas.Links2.LevelSurface.ExpRadial
import Canon.Lemmas.Links2.Manifold.BicollarRegion
import Canon.Lemmas.Manifold.Orientation.Diffeomorph
import Canon.Lemmas.Manifold.Orientation.Pullback
import Canon.Lemmas.Surface.TorusType
import Canon.Lemmas.Surface.TypeCircle
import Canon.Published2.BoundingDiscs.Sanity
import Canon.Published2.Heegaard.StandardSplitting
import Canon.Surface.Basic.Witnesses.TorusNotSphere
import Canon.TopManifold.Witnesses.ClosedSurface

/-!
# Tests for `Published2.Heegaard.IsStandardSplitting`

* Examples: the unit sphere, of genus zero, and the standard torus with a meridian and a longitude.
* Non-examples on the standard torus: no curves; a wrong region; a curve that meets the meridian
  twice; the diagonal in place of either curve.
* Properties: the surface with its bicollar determines its orientation and the lower side; the
  curves of one system are disjoint; the splitting may be turned over.
-/

namespace Published2.Heegaard.StandardSplittingSanity

open BoundingDiscs Function Metric Real Set Topology
open scoped Manifold ContDiff

section General

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {J : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F]
  [ChartedSpace H F] [IsManifold J 1 F] {g : ℕ} {o : Manifold.Orientation J F}
  {C : F × ℝ → EuclideanSpace ℝ (Fin 3)} {V V' : Set (EuclideanSpace ℝ (Fin 3))}
  {α β α' β' : Fin g → Circle → F}

/-- Property. The surface with its bicollar determines the lower side `V`. -/
theorem lower_side_unique (h : IsStandardSplitting g o C V α β)
    (h' : IsStandardSplitting g o C V' α' β') : V = V' :=
  have := h.isOfType.nonempty
  BicollarRegion.eq_of_isBicollarBounding h.isBicollarBounding h'.isBicollarBounding

/-- Property. The surface with its bicollar determines the orientation of the surface: the other
orientation is none of a splitting. -/
theorem not_isStandardSplitting_neg (h : IsStandardSplitting g o C V α β) :
    ¬ IsStandardSplitting g (-o) C V' α' β' := fun h' => by
  obtain ⟨p⟩ := h.isOfType.nonempty
  have h1 := h'.preserves (p, 0)
  rw [Manifold.Orientation.neg_prod] at h1
  exact h1.not_neg (Manifold.Orientation.preservesAt_neg_neg_iff.2 (h.preserves (p, 0)))

/-- Property. The splitting may be turned over: the upper side becomes the lower one, the surface
is oriented the other way, and the two systems of meridians change places. -/
theorem turnOver (h : IsStandardSplitting g o C V α β) :
    IsStandardSplitting g (-o) (fun q => C (q.1, -q.2)) (closure V)ᶜ β α := by
  refine ⟨h.isOfType, BicollarRegion.reverse h.isBicollarBounding, fun q => ?_, ?_, ?_, ?_⟩
  · have ho : ((-o).prod Manifold.lineOrientation).Preserves (o.prod Manifold.lineOrientation)
        (Prod.map id fun t : ℝ => -t) := by
      have := Manifold.Orientation.Preserves.prodMap (-o).preservesAt_id
        LevelSurface.preserves_neg_line mdifferentiable_id mdifferentiable_id.neg
      rwa [Manifold.Orientation.neg_prod_neg] at this
    exact Manifold.Orientation.PreservesAt.comp (h.preserves (q.1, -q.2)) (ho q)
      ((h.isBicollarBounding.1.contMDiff _).mdifferentiableAt (by simp))
      (mdifferentiableAt_id.prodMap mdifferentiableAt_id.neg)
  · exact ⟨h.4.2, h.4.1, fun i j hij => (h.4.3 j i hij.symm).symm,
      fun i => by simpa only [inter_comm] using h.4.4 i, fun i => (h.4.5 i).symm⟩
  · simpa using h.boundDisjointDiscsIn_compl
  · obtain ⟨D, hD, hdisj⟩ := h.boundDisjointDiscsIn
    refine ⟨D, fun i => ⟨by simpa using (hD i).1, ?_⟩, hdisj⟩
    refine Subset.trans (by simpa using (hD i).2) ?_
    rw [← interior_compl, compl_compl]
    exact interior_maximal subset_closure h.isBicollarBounding.2.2.1

/-- Property. The curves of one system are pairwise disjoint. -/
theorem pairwise_disjoint (h : IsStandardSplitting g o C V α β) :
    (Pairwise fun i j => Disjoint (range (α i)) (range (α j))) ∧
      Pairwise fun i j => Disjoint (range (β i)) (range (β j)) := by
  have key : ∀ {U : Set (EuclideanSpace ℝ (Fin 3))} {γ : Fin g → Circle → F},
      BoundDisjointDiscsIn U (fun i => range fun z => C (γ i z, 0)) →
      Pairwise fun i j => Disjoint (range (γ i)) (range (γ j)) := by
    rintro U γ ⟨D, hD, hdisj⟩ i j hij
    have hs : ∀ i, (range fun z => C (γ i z, 0)) ⊆ D i := fun i => by
      obtain ⟨f, -, -, -, h1, h2⟩ := (hD i).1
      exact h1 ▸ h2.symm.subset.trans (image_mono sphere_subset_closedBall)
    refine disjoint_left.2 ?_
    rintro _ ⟨z, rfl⟩ ⟨w, hw⟩
    exact disjoint_left.1 (hdisj hij) (hs i (mem_range_self z))
      (hs j ⟨w, congrArg (fun p => C (p, 0)) hw⟩)
  exact ⟨key h.boundDisjointDiscsIn, key h.boundDisjointDiscsIn_compl⟩

end General

/-- Example. The unit sphere gives the splitting of genus zero; there are no curves. -/
theorem isStandardSplitting_sphere
    (α β : Fin 0 → Circle → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    IsStandardSplitting 0 (Manifold.sphereOrientation 2) LevelSurface.expRadial (ball 0 1) α β := by
  have h : ∀ (x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (t : ℝ),
      ‖LevelSurface.expRadial (x, t)‖ = Real.exp t := fun x t => LevelSurface.norm_expRadial (x, t)
  refine ⟨TopManifold.isOfType_sphere, ⟨LevelSurface.isLocalDiffeomorph_expRadial,
    LevelSurface.injective_expRadial, isOpen_ball, ?_, fun x t => ?_⟩,
    LevelSurface.preserves_expRadial two_pos even_two,
    ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩,
    ⟨fun _ => ∅, fun i => i.elim0, fun i => i.elim0⟩,
    ⟨fun _ => ∅, fun i => i.elim0, fun i => i.elim0⟩⟩
  · rw [frontier_ball _ one_ne_zero]
    ext x
    constructor
    · exact fun hx => ⟨(⟨x, hx⟩, 0), ⟨mem_univ _, rfl⟩, by simp [LevelSurface.expRadial]⟩
    · rintro ⟨⟨y, t⟩, ⟨-, rfl : t = 0⟩, rfl⟩
      simp [h]
  · rw [mem_ball_zero_iff, h, Real.exp_lt_one_iff]

/-- Example. The standard torus in space, for one of its orientations. -/
theorem exists_isStandardSplitting_torus :
    ∃ o : Manifold.Orientation ((𝓡 1).prod (𝓡 1)) (Circle × Circle),
      IsStandardSplitting 1 o torusCollar solidTorus torusMeridian torusLongitude := by
  obtain ⟨o, ho⟩ := exists_preserves_torusCollar
  exact ⟨o, Surface.isOfType_torus, isBicollarBounding_torusCollar, ho, isGeometricallyDual_torus,
    boundDisjointDiscsIn_meridian (image_mono (prod_mono_left (subset_univ _))),
    boundDisjointDiscsIn_longitude Subset.rfl⟩

/-- The two real points of the circle are different. -/
theorem one_ne_neg_one_circle : (1 : Circle) ≠ -1 := fun h =>
  absurd (congrArg (fun z : Circle => (z : ℂ)) h) (by norm_num)

section NonExamples

variable (o : Manifold.Orientation ((𝓡 1).prod (𝓡 1)) (Circle × Circle))

/-- Non-example. The torus without curves is no splitting of genus zero. -/
theorem not_isStandardSplitting_zero (α β : Fin 0 → Circle → Circle × Circle) :
    ¬ IsStandardSplitting 0 o torusCollar solidTorus α β := fun h =>
  Surface.not_isOfType_torus_zero h.isOfType

/-- Non-example. The upright disc in the solid torus, which the meridian bounds, is no side of the
torus. -/
theorem not_isStandardSplitting_upright :
    ¬ IsStandardSplitting 1 o torusCollar (tube '' ({1} ×ˢ ball 0 1)) torusMeridian
      torusLongitude := fun h => by
  have h1 := (h.isBicollarBounding.2.2.2.2 (-1, 1) (-1)).2 (by norm_num)
  rw [torusCollar, injective_tube.mem_set_image] at h1
  exact one_ne_neg_one_circle (h1.1 : (-1 : Circle) = 1).symm

/-- Non-example. A small round circle on the torus bounds a disc outside, but meets the meridian
twice. -/
theorem not_isStandardSplitting_round :
    ¬ IsStandardSplitting 1 o torusCollar solidTorus torusMeridian torusRound := fun h => by
  have h1 := (h.isGeometricallyDual.existsUnique_mem 0).unique
    (y₁ := torusRound 0 (Circle.exp (π / 2))) (y₂ := torusRound 0 (Circle.exp (-(π / 2))))
    ⟨⟨_, Prod.ext (by simp [torusMeridian, torusRound]) rfl⟩, mem_range_self _⟩
    ⟨⟨_, Prod.ext (by simp [torusMeridian, torusRound]) rfl⟩, mem_range_self _⟩
  have h2 : Circle.exp 1 = Circle.exp (-1) := by
    simpa [torusRound] using (Prod.ext_iff.1 h1).2
  have hπ := Real.pi_gt_three
  have h3 : Complex.arg (Circle.exp 1) = Complex.arg (Circle.exp (-1)) := by rw [h2]
  rw [Circle.arg_exp (by linarith) (by linarith), Circle.arg_exp (by linarith) (by linarith)] at h3
  norm_num at h3

/-- Non-example. The diagonal of the torus bounds no disc in the solid torus. -/
theorem not_isStandardSplitting_diagonal_left :
    ¬ IsStandardSplitting 1 o torusCollar solidTorus (fun _ w => (w, w)) torusLongitude := by
  intro h
  have hg : Continuous fun x => (FarFloer.Contact.spaceCoord x).1 :=
    continuous_fst.comp FarFloer.Contact.spaceCoord.continuous
  have hc : Continuous fun w : Circle => torusCollar ((w, w), 0) :=
    isLocalDiffeomorph_torusCollar.contMDiff.continuous.comp (by fun_prop)
  have ht : ∀ p, (FarFloer.Contact.spaceCoord (tube p)).1 = expCircle (p.1, p.2.re) := fun p => by
    simp [tube]
  refine BoundingDiscsTests.not_boundsDiscIn_of_winding hg (fun x hx => ?_) hc rfl
    (fun w => Real.exp (-(w : ℂ)).re) (fun w => Real.exp_pos _) (fun w => ?_)
    ((BoundingDiscsTests.of_boundDisjointDiscsIn h.boundDisjointDiscsIn).1 0)
  · obtain ⟨p, rfl⟩ : ∃ p, tube p = x := by
      rcases hx with ⟨p, -, rfl⟩ | ⟨w, rfl⟩
      exacts [⟨p, rfl⟩, ⟨_, rfl⟩]
    rw [ht, ← norm_ne_zero_iff, norm_expCircle]
    exact (Real.exp_pos _).ne'
  · rw [torusCollar, ht]
    simp [expCircle]

/-- Non-example. The diagonal of the torus bounds no disc outside the solid torus. -/
theorem not_isStandardSplitting_diagonal_right :
    ¬ IsStandardSplitting 1 o torusCollar solidTorus torusMeridian (fun _ w => (w, w)) := by
  intro h
  let g : EuclideanSpace ℝ (Fin 3) → ℂ := fun x => Complex.equivRealProdCLM.symm
    (Real.log (max ‖(FarFloer.Contact.spaceCoord x).1‖ (Real.exp (-1))),
      (FarFloer.Contact.spaceCoord x).2)
  have hm : ∀ x : ℝ, 0 < max x (Real.exp (-1)) := fun x => lt_max_of_lt_right (Real.exp_pos _)
  have hg : Continuous g := by
    refine Complex.equivRealProdCLM.symm.continuous.comp (Continuous.prodMk ?_
      (continuous_snd.comp FarFloer.Contact.spaceCoord.continuous))
    exact Continuous.log ((continuous_fst.comp
      FarFloer.Contact.spaceCoord.continuous).norm.max continuous_const) fun x => (hm _).ne'
  have hc : Continuous fun w : Circle => torusCollar ((-w, -w), 0) :=
    isLocalDiffeomorph_torusCollar.contMDiff.continuous.comp (by fun_prop)
  refine BoundingDiscsTests.not_boundsDiscIn_of_winding hg (fun x hx => ?_) hc ?_
    (fun w => 1) (fun w => one_pos) (fun w => ?_)
    ((BoundingDiscsTests.of_boundDisjointDiscsIn h.boundDisjointDiscsIn_compl).1 0)
  · intro h0
    have h1 : Real.log (max ‖(FarFloer.Contact.spaceCoord x).1‖ (Real.exp (-1))) = 0 :=
      congrArg Complex.re h0
    have h2 : (FarFloer.Contact.spaceCoord x).2 = 0 := congrArg Complex.im h0
    have h3 : ‖(FarFloer.Contact.spaceCoord x).1‖ = 1 := by
      have h4 := Real.eq_one_of_pos_of_log_eq_zero (hm _) h1
      have h5 : Real.exp (-1) < 1 := Real.exp_lt_one_iff.2 (by norm_num)
      rcases max_choice ‖(FarFloer.Contact.spaceCoord x).1‖ (Real.exp (-1)) with h6 | h6
      · exact h6.symm.trans h4
      · exact absurd (h6.symm.trans h4) h5.ne
    have hx' : tube (⟨(FarFloer.Contact.spaceCoord x).1, mem_sphere_zero_iff_norm.2 h3⟩, 0) =
        x := by
      refine FarFloer.Contact.spaceCoord.symm_apply_eq.2 (Prod.ext ?_ h2.symm)
      simp [expCircle]
    rcases hx with hx | ⟨w, hw⟩
    · exact hx (subset_closure ⟨_, ⟨mem_univ _, mem_ball_self one_pos⟩, hx'⟩)
    · have h4 := congrArg (fun p : Circle × ℂ => ‖p.2‖) (injective_tube (hw.trans hx'.symm))
      simp [norm_expCircle] at h4
  · exact (Equiv.neg Circle).surjective.range_comp fun w => torusCollar ((w, w), 0)
  · have h1 : torusCollar ((-w, -w), 0) = tube (-w, w) := by
      simp [torusCollar, expCircle]
    have h2 : FarFloer.Contact.spaceCoord (tube (-w, w)) =
        (expCircle (-w, (w : ℂ).re), (w : ℂ).im) := by
      simp [tube]
    have h3 := (abs_le.1 ((Complex.abs_re_le_norm w).trans_eq w.norm_coe)).1
    change Complex.equivRealProdCLM.symm _ = _
    rw [h1, h2, norm_expCircle, max_eq_left (Real.exp_le_exp.2 h3), Real.log_exp]
    simp [Complex.equivRealProdCLM_symm_apply, Complex.re_add_im]

end NonExamples

end Published2.Heegaard.StandardSplittingSanity
