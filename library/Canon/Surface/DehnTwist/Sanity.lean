/-
Tests for Dehn twists.
-/
import Canon.Surface.DehnTwist
import Canon.Lemmas.Manifold.CollaredDomain
import Canon.Lemmas.Manifold.Orientation.CollarTwist
import Canon.Lemmas.Surface.AnnulusExtension
import Canon.Lemmas.Surface.AnnulusTwist
import Canon.Lemmas.Surface.MappingClassExamples
import Canon.Lemmas.Surface.TorusShear
import Canon.Lemmas.Surface.TorusTwistClass
import Canon.Manifold.Orientation.Interval
import Canon.Manifold.Orientation.Interval.Sanity
import Canon.Lemmas.Manifold.Orientation.Basic
import Canon.Lemmas.Manifold.Orientation.PreservesAt
import Canon.Lemmas.Manifold.Orientation.Prod
import Canon.Lemmas.Manifold.Orientation.Neg

/-!
# Tests for `Surface.IsDehnTwist`

* The torus `Circle × Circle` with its product orientation: the mapping class of the linear shear
  `(z, w) ↦ (z * w, w)`, with matrix rows `(1, 1)` and `(0, 1)`, is a Dehn twist about every
  circle `Circle × {w₀}` (`isDehnTwist_torus`).  The band around the circle is
  `(z, s) ↦ (z, w₀ * exp (i (s - 1 / 2)))`, which preserves orientation
  (`Surface.TorusShear.preserves_band`), and the twist of the band is isotopic to the linear
  shear.  This class has infinite order (`exists_isDehnTwist_torus_not_isOfFinOrder`).
* Handedness, the converse: whatever the annular neighbourhood, a matrix whose mapping class is
  a Dehn twist about `Circle × {1}` has rows `(1, 1)` and `(0, 1)`
  (`modHom_eq_twistMatrix_of_isDehnTwist`, `isDehnTwist_torus_modHom_iff`).  So the trivial
  class, the inverse (the left-handed twist) and the square of the twist are not Dehn twists
  about `Circle × {1}` (`not_isDehnTwist_torus_one`, `not_isDehnTwist_torus_inv`,
  `not_isDehnTwist_torus_sq`), and the curve matters: only the matrix with rows `(1, 0)` and
  `(-1, 1)` gives a Dehn twist about `{1} × Circle` (`isDehnTwist_torus_snd_modHom_iff`,
  `not_isDehnTwist_torus_snd_twistMatrix`).
* The mapping class of `(z, w) ↦ (z, z⁻¹ * w)`, with matrix rows `(1, 0)` and `(-1, 1)`, is a
  Dehn twist about every circle `{z₀} × Circle` (`isDehnTwist_torus_snd`); the twists about
  `Circle × {1}` and `{1} × Circle` satisfy the braid relation and do not commute
  (`exists_isDehnTwist_torus_braid`).
* Marked points: the twist about `Circle × {1}` is a Dehn twist of the torus with a marked point
  off the band (`exists_isDehnTwist_torus_marked`).
* The annulus `Circle × [0, 1]` itself: the class of the twist by one turn is a Dehn twist about
  the core circle (`isDehnTwist_annulus`), of infinite order since isotopies fix the boundary
  (`exists_isDehnTwist_annulus_not_isOfFinOrder`).
* First properties: the curve of a Dehn twist is a simple closed curve
  (`isSimpleClosedCurve_of_isDehnTwist`) which misses the marked points
  (`disjoint_of_isDehnTwist`); so the empty set, a point, a set through a marked point are not
  curves of Dehn twists (`not_isDehnTwist_empty`, `not_isDehnTwist_singleton`,
  `not_isDehnTwist_of_mem`, `not_isDehnTwist_annulus_core_marked`); nor is a curve without an
  annular neighbourhood free of marked points (`not_isDehnTwist_annulus_off_core_marked`).
* Existence on any Hausdorff surface: every orientation-preserving smoothly embedded closed
  annulus off the marked points carries a Dehn twist about its core circle
  (`exists_isDehnTwist_of_annulus`).
* The core circle: the class of the twist of an embedded annulus is a Dehn twist about each of
  its parallel circles `e (Circle × {t})`, `0 < t < 1` (`isDehnTwist_parallel`), because the
  twist of a sub-annulus, which has the orientation of the annulus (`preserves_rescale`), lies
  in the same mapping class (`exists_annulus_core`).
* Naturality: `g T_c g⁻¹` is a Dehn twist about `g(c)` (`isDehnTwist_conj`).
* Orientation: a Dehn twist for the reversed orientation is the inverse of a Dehn twist for the
  original orientation (`isDehnTwist_inv_of_isDehnTwist_neg`).
-/

namespace Surface.DehnTwistSanity

open scoped Manifold ContDiff
open Set Topology Module Surface.TorusShear

/-! ### The torus -/

/-- Convention (handedness, the torus value).  On the torus `Circle × Circle` with its product
orientation, the mapping class of the linear shear `(z, w) ↦ (z * w, w)`, with matrix rows
`(1, 1)` and `(0, 1)`, is a right-handed Dehn twist about each circle `Circle × {w₀}`. -/
theorem isDehnTwist_torus (w₀ : Circle) :
    IsDehnTwist torusOrientation (∅ : Set (Circle × Circle)) (range fun z : Circle => (z, w₀))
      (Torus.modHom torusOrientation Torus.twistMatrix) := by
  obtain ⟨a, rfl⟩ := Circle.exp_surjective w₀
  obtain ⟨f, hf1, hf2, hf3⟩ := exists_twist_band 1 a
  refine ⟨band a, f, isEmbedding_band a, contMDiff_band a, preserves_band a, disjoint_empty _,
    band_image_core a, fun p => ?_, hf2, ?_⟩
  · have h := hf1 p
    rwa [Int.cast_one] at h
  · rw [hf3, shearMatrix_one]

/-- Example with infinite order: about each circle `Circle × {w₀}` of the torus there is a Dehn
twist no positive power of which is trivial. -/
theorem exists_isDehnTwist_torus_not_isOfFinOrder (w₀ : Circle) :
    ∃ φ : Mod torusOrientation (∅ : Set (Circle × Circle)),
      IsDehnTwist torusOrientation ∅ (range fun z : Circle => (z, w₀)) φ ∧ ¬ IsOfFinOrder φ := by
  refine ⟨_, isDehnTwist_torus w₀, ?_⟩
  rw [isOfFinOrder_iff_pow_eq_one]
  rintro ⟨k, hk, h1⟩
  rw [← map_pow, ← map_one (Torus.modHom torusOrientation)] at h1
  exact Torus.twistMatrix_pow_ne_one hk.ne' (Torus.modHom_injective torusOrientation h1)

/-! ### The annulus -/

/-- The model itself: on the closed annulus `Circle × [0, 1]`, the class of the twist by one
turn is a Dehn twist about the core circle. -/
theorem isDehnTwist_annulus :
    IsDehnTwist (circleOrientation.prod (Manifold.Orientation.icc 0 1))
      (∅ : Set (Circle × Icc (0 : ℝ) 1)) {p | (p.2 : ℝ) = 1 / 2}
      (QuotientGroup.mk ⟨AnnulusTwist.twist 1, AnnulusTwist.twist_one_mem_diffeoGroup _⟩) :=
  ⟨id, _, IsEmbedding.id, contMDiff_id, fun x => Manifold.Orientation.preservesAt_id _ x,
    disjoint_empty _, image_id _, fun _ => rfl, fun x hx => (hx ⟨x, rfl⟩).elim, rfl⟩

/-- On the annulus, whose boundary is fixed by isotopies, there is a Dehn twist about the core
circle no positive power of which is trivial. -/
theorem exists_isDehnTwist_annulus_not_isOfFinOrder :
    ∃ φ : Mod (circleOrientation.prod (Manifold.Orientation.icc 0 1))
        (∅ : Set (Circle × Icc (0 : ℝ) 1)),
      IsDehnTwist (circleOrientation.prod (Manifold.Orientation.icc 0 1)) ∅
        {p | (p.2 : ℝ) = 1 / 2} φ ∧ ¬ IsOfFinOrder φ :=
  ⟨_, isDehnTwist_annulus, AnnulusTwist.not_isOfFinOrder_mk_twist _⟩

/-! ### First properties -/

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [T2Space S]
  {o : Manifold.Orientation I S} {P : Set S} {c : Set S} {φ : Mod o P}

/-- The curve of a Dehn twist is a simple closed curve. -/
theorem isSimpleClosedCurve_of_isDehnTwist (h : IsDehnTwist o P c φ) :
    IsSimpleClosedCurve c := by
  obtain ⟨e, f, he, -, -, -, hc, -⟩ := h
  refine ⟨fun z => e (z, ⟨1 / 2, by norm_num, by norm_num⟩),
    he.comp (isEmbedding_prodMkLeft _), ?_⟩
  rw [← hc]
  ext x
  constructor
  · rintro ⟨z, rfl⟩
    exact ⟨_, rfl, rfl⟩
  · rintro ⟨p, hp, rfl⟩
    exact ⟨p.1, congrArg e (Prod.ext rfl (Subtype.ext (Eq.symm hp)))⟩

/-- The curve of a Dehn twist misses the marked points. -/
theorem disjoint_of_isDehnTwist (h : IsDehnTwist o P c φ) : Disjoint c P := by
  obtain ⟨e, f, -, -, -, hP, hc, -⟩ := h
  rw [← hc]
  exact hP.mono_left (image_subset_range _ _)

/-- Non-example: the empty set is not the curve of a Dehn twist. -/
theorem not_isDehnTwist_empty (φ : Mod o P) : ¬ IsDehnTwist o P ∅ φ := by
  intro h
  obtain ⟨γ, -, hγ⟩ := isSimpleClosedCurve_of_isDehnTwist h
  exact (range_nonempty γ).ne_empty hγ

/-- Non-example: a single point is not the curve of a Dehn twist. -/
theorem not_isDehnTwist_singleton (x : S) (φ : Mod o P) : ¬ IsDehnTwist o P {x} φ := by
  intro h
  obtain ⟨γ, hγ, hr⟩ := isSimpleClosedCurve_of_isDehnTwist h
  have h1 : γ 1 = x := by
    have : γ 1 ∈ ({x} : Set S) := hr ▸ mem_range_self 1
    exact this
  have h2 : γ (-1) = x := by
    have : γ (-1) ∈ ({x} : Set S) := hr ▸ mem_range_self (-1)
    exact this
  have h3 : (1 : Circle) = -1 := hγ.injective (h1.trans h2.symm)
  have h4 : ((1 : Circle) : ℂ) = ((-1 : Circle) : ℂ) := congrArg _ h3
  norm_num at h4

/-- Non-example: a set through a marked point is not the curve of a Dehn twist. -/
theorem not_isDehnTwist_of_mem {x : S} (hx : x ∈ c) (hxP : x ∈ P) (φ : Mod o P) :
    ¬ IsDehnTwist o P c φ :=
  fun h => (disjoint_of_isDehnTwist h).le_bot ⟨hx, hxP⟩

/-- Naturality: a diffeomorphism `g` of the marked surface carries a Dehn twist about `c` to a
Dehn twist about `g '' c`, by conjugation, `T_{g(c)} = g T_c g⁻¹`. -/
theorem isDehnTwist_conj (h : IsDehnTwist o P c φ) (g : diffeoGroup o P) :
    IsDehnTwist o P ((g : S ≃ₜ S) '' c)
      ((QuotientGroup.mk g : Mod o P) * φ * (QuotientGroup.mk g : Mod o P)⁻¹) := by
  obtain ⟨e, f, he, hsm, hor, hP, hc, hfe, hfo, rfl⟩ := h
  refine ⟨(g : S ≃ₜ S) ∘ e, g * f * g⁻¹, (g : S ≃ₜ S).isEmbedding.comp he,
    (contMDiff_of_mem_diffeoGroup g.2).comp hsm, ?_, ?_, ?_, ?_, ?_, rfl⟩
  · intro x
    exact Manifold.Orientation.PreservesAt.comp (g.2.1.1.2.2 (e x)) (hor x)
      ((contMDiff_of_mem_diffeoGroup g.2).mdifferentiableAt (by simp))
      (hsm.mdifferentiableAt (by simp))
  · rw [range_comp]
    have hgP : (g : S ≃ₜ S) '' P = P := g.2.2
    have h1 := (disjoint_image_iff (g : S ≃ₜ S).injective).2 hP
    rwa [hgP] at h1
  · rw [← hc, image_image]
    rfl
  · intro p
    change (g : S ≃ₜ S) ((f : S ≃ₜ S) ((g : S ≃ₜ S).symm ((g : S ≃ₜ S) (e p)))) = _
    rw [Homeomorph.symm_apply_apply, hfe]
    rfl
  · intro x hx
    change (g : S ≃ₜ S) ((f : S ≃ₜ S) ((g : S ≃ₜ S).symm x)) = x
    have hx' : (g : S ≃ₜ S).symm x ∉ range e := by
      rintro ⟨p, hp⟩
      exact hx ⟨p, by simp [hp]⟩
    rw [hfo _ hx', Homeomorph.apply_symm_apply]

/-- Orientation: a right-handed Dehn twist for the reversed orientation is the inverse of a
right-handed Dehn twist for the original one.  The same diffeomorphism `f` is read in the
mapping class groups of both orientations. -/
theorem isDehnTwist_inv_of_isDehnTwist_neg {f : S ≃ₜ S} (hf : f ∈ diffeoGroup o P)
    (hf' : f ∈ diffeoGroup (-o) P)
    (h : IsDehnTwist (-o) P c (QuotientGroup.mk ⟨f, hf'⟩ : Mod (-o) P)) :
    IsDehnTwist o P c (QuotientGroup.mk ⟨f, hf⟩ : Mod o P)⁻¹ := by
  obtain ⟨e, f₁, he, hsm, hor, hP, hc, hfe, hfo, hcl⟩ := h
  have hgrp : ∀ g : S ≃ₜ S, g ∈ diffeoGroup (-o) P → g ∈ diffeoGroup o P := by
    rintro g ⟨⟨⟨h1, h2, h3⟩, h4⟩, h5⟩
    refine ⟨⟨⟨h1, h2, ?_⟩, h4⟩, h5⟩
    have h3' : (-o).Preserves (-o) g := h3
    have h6 : o.Preserves (- -o) g := Manifold.Orientation.neg_preserves_iff.1 h3'
    have h7 : (- -o).Preserves o id := Manifold.Orientation.neg_preserves_iff.2
      (fun x => Manifold.Orientation.preservesAt_id _ x)
    intro x
    have h8 := Manifold.Orientation.PreservesAt.comp (h7 (g x)) (h6 x) mdifferentiableAt_id
      (h1.mdifferentiableAt (by simp))
    exact h8
  have hf₁ : (f₁ : S ≃ₜ S) ∈ diffeoGroup o P := hgrp _ f₁.2
  have hiso : SmoothIsotopicThrough I (diffeoGroup o P) (f₁ : S ≃ₜ S) f := by
    obtain ⟨F, hF, hs, h0, h1⟩ := Mod.mk_eq_mk_iff.1 hcl
    exact ⟨F, fun t => hgrp _ (hF t), hs, h0, h1⟩
  have hcl' : (QuotientGroup.mk ⟨f₁, hf₁⟩ : Mod o P) = QuotientGroup.mk ⟨f, hf⟩ :=
    Mod.mk_eq_mk_iff.2 hiso
  -- the flip of the annulus
  let ι : Circle × Icc (0 : ℝ) 1 → Circle × Icc (0 : ℝ) 1 := Prod.map (fun z => z⁻¹) id
  have hιι : ∀ p, ι (ι p) = p := fun p => Prod.ext (inv_inv _) rfl
  have hιsm : ContMDiff ((𝓡 1).prod (𝓡∂ 1)) ((𝓡 1).prod (𝓡∂ 1)) ∞ ι :=
    ((contMDiff_inv (𝓡 1) ∞).comp contMDiff_fst).prodMk contMDiff_snd
  have hιc : Continuous ι := hιsm.continuous
  have hιemb : IsEmbedding ι :=
    (Homeomorph.mk ⟨ι, ι, hιι, hιι⟩ hιc hιc).isEmbedding
  have hιor : (circleOrientation.prod (Manifold.Orientation.icc 0 1)).Preserves
      (-(circleOrientation.prod (Manifold.Orientation.icc 0 1))) ι := by
    rw [← Manifold.Orientation.neg_prod]
    exact Manifold.Orientation.Preserves.prodMap reverses_circleOrientation_inv
      (fun x => Manifold.Orientation.preservesAt_id _ x)
      ((contMDiff_inv (𝓡 1) 1).mdifferentiable one_ne_zero) mdifferentiable_id
  have hor' : (-(circleOrientation.prod (Manifold.Orientation.icc 0 1))).Preserves o e :=
    Manifold.Orientation.neg_preserves_iff.2 hor
  have hιtw : ∀ p, AnnulusTwist.twist 1 (ι (AnnulusTwist.twist 1 p)) = ι p := by
    intro p
    simp only [ι, AnnulusTwist.twist_apply, Prod.map_apply, id_eq]
    refine Prod.ext ?_ rfl
    simp [mul_comm]
  have hrange : range (e ∘ ι) = range e := by
    rw [range_comp, (Function.Involutive.surjective hιι).range_eq, image_univ]
  refine ⟨e ∘ ι, ⟨f₁, hf₁⟩⁻¹, he.comp hιemb, hsm.comp hιsm, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    exact Manifold.Orientation.PreservesAt.comp (hor' (ι x)) (hιor x)
      (hsm.mdifferentiableAt (by simp)) (hιsm.mdifferentiableAt (by simp))
  · rw [hrange]
    exact hP
  · rw [← hc, image_comp]
    congr 1
    ext p
    constructor
    · rintro ⟨q, hq, rfl⟩
      exact hq
    · intro hp
      exact ⟨ι p, hp, hιι p⟩
  · intro p
    change (f₁ : S ≃ₜ S).symm (e (ι p)) = e (ι (AnnulusTwist.twist 1 p))
    rw [Homeomorph.symm_apply_eq, hfe, hιtw]
  · intro x hx
    rw [hrange] at hx
    change (f₁ : S ≃ₜ S).symm x = x
    rw [Homeomorph.symm_apply_eq, hfo x hx]
  · rw [← hcl']
    rfl

/-! ### Existence, and the choice of the core circle -/

/-- The sub-annulus `Circle × [α, α + β]` of the closed annulus, parametrised by the closed
annulus through `(z, s) ↦ (z, α + β s)`, has the orientation of the annulus. -/
theorem preserves_rescale {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 < β) (hαβ : α + β ≤ 1) :
    (circleOrientation.prod (Manifold.Orientation.icc 0 1)).Preserves
      (circleOrientation.prod (Manifold.Orientation.icc 0 1))
      (AnnulusExtension.rescale α β) := by
  have hmaps : ∀ t ∈ Icc (0 : ℝ) 1, α + β * t ∈ Icc (0 : ℝ) 1 := fun t ht =>
    ⟨add_nonneg hα (mul_nonneg hβ.le ht.1), by nlinarith [ht.2]⟩
  have hφ : ContDiff ℝ 1 fun t : ℝ => α + β * t :=
    contDiff_const.add (contDiff_const.mul contDiff_id)
  have hfun : AnnulusExtension.rescale α β =
      Prod.map id (fun s : Icc (0 : ℝ) 1 => (⟨α + β * s, hmaps s s.2⟩ : Icc (0 : ℝ) 1)) := by
    funext p
    exact Prod.ext rfl (Set.projIcc_of_mem zero_le_one (hmaps p.2 p.2.2))
  rw [hfun]
  refine Manifold.Orientation.Preserves.prodMap
    (fun x => Manifold.Orientation.preservesAt_id _ x) (fun z => ?_) mdifferentiable_id
    (fun z => Manifold.Orientation.icc_mdifferentiableAt_of_contDiff 0 1 0 1 _ hφ hmaps z)
  refine Manifold.Orientation.icc_preservesAt_icc_of_pos 0 1 0 1 _ hφ hmaps z ?_
  have hd : HasDerivAt (fun t : ℝ => α + β * t) β z := by
    simpa using ((hasDerivAt_id (z : ℝ)).const_mul β).const_add α
  rw [hd.deriv]
  exact hβ

/-- Existence: every orientation-preserving smoothly embedded closed annulus which misses the
marked points carries a Dehn twist about its core circle. -/
theorem exists_isDehnTwist_of_annulus {e : Circle × Icc (0 : ℝ) 1 → S} (he : IsEmbedding e)
    (hsm : ContMDiff ((𝓡 1).prod (𝓡∂ 1)) I ∞ e)
    (hor : (circleOrientation.prod (Manifold.Orientation.icc 0 1)).Preserves o e)
    (hP : Disjoint (range e) P) :
    ∃ φ : Mod o P, IsDehnTwist o P (e '' {p | (p.2 : ℝ) = 1 / 2}) φ := by
  obtain ⟨f, hfe, hfo⟩ := AnnulusExtension.exists_twist o he.injective hsm
    (AnnulusExtension.bijective_mfderiv_of_preserves hor) hP
  exact ⟨_, e, f, he, hsm, hor, hP, rfl, hfe, hfo, rfl⟩

/-- The core circle may sit at any height.  If `f` is the twist of the embedded annulus `e`,
then for `0 < t < 1` and `0 ≤ u ≤ 1` a sub-annulus `e'` of `e` has the circle `e (Circle × {t})`
at its height `u`, and the twist `f'` of `e'` lies in the mapping class of `f`. -/
theorem exists_annulus_core {e : Circle × Icc (0 : ℝ) 1 → S} {f : diffeoGroup o P}
    (he : IsEmbedding e) (hsm : ContMDiff ((𝓡 1).prod (𝓡∂ 1)) I ∞ e)
    (hor : (circleOrientation.prod (Manifold.Orientation.icc 0 1)).Preserves o e)
    (hP : Disjoint (range e) P)
    (hfe : ∀ p, (f : S ≃ₜ S) (e p) = e (AnnulusTwist.twist 1 p))
    (hfo : ∀ x, x ∉ range e → (f : S ≃ₜ S) x = x)
    {t u : ℝ} (ht0 : 0 < t) (ht1 : t < 1) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    ∃ (e' : Circle × Icc (0 : ℝ) 1 → S) (f' : diffeoGroup o P),
      IsEmbedding e' ∧ ContMDiff ((𝓡 1).prod (𝓡∂ 1)) I ∞ e' ∧
      (circleOrientation.prod (Manifold.Orientation.icc 0 1)).Preserves o e' ∧
      Disjoint (range e') P ∧ e' '' {p | (p.2 : ℝ) = u} = e '' {p | (p.2 : ℝ) = t} ∧
      (∀ p, (f' : S ≃ₜ S) (e' p) = e' (AnnulusTwist.twist 1 p)) ∧
      (∀ x, x ∉ range e' → (f' : S ≃ₜ S) x = x) ∧
      (QuotientGroup.mk f' : Mod o P) = QuotientGroup.mk f := by
  have hβ : 0 < min t (1 - t) := lt_min ht0 (by linarith)
  have hβt : min t (1 - t) ≤ t := min_le_left _ _
  have hβ1 : min t (1 - t) ≤ 1 - t := min_le_right _ _
  have hβu : min t (1 - t) * u ≤ min t (1 - t) := mul_le_of_le_one_right hβ.le hu1
  have hβu0 : 0 ≤ min t (1 - t) * u := mul_nonneg hβ.le hu0
  have hα : 0 ≤ t - min t (1 - t) * u := by linarith
  have hαβ : t - min t (1 - t) * u + min t (1 - t) ≤ 1 := by linarith
  have hr := AnnulusExtension.contMDiff_rescale hα hβ.le hαβ
  obtain ⟨f', h1, h2, h3⟩ := AnnulusExtension.exists_twist_rescale o he.injective hsm
    (AnnulusExtension.bijective_mfderiv_of_preserves hor) hP hfe hfo hα hβ hαβ
  refine ⟨e ∘ AnnulusExtension.rescale (t - min t (1 - t) * u) (min t (1 - t)), f',
    he.comp (AnnulusExtension.isEmbedding_rescale hα hβ hαβ), hsm.comp hr, fun x => ?_,
    hP.mono_left (range_comp_subset_range _ _), ?_, h1, h2, h3⟩
  · exact Manifold.Orientation.PreservesAt.comp (hor _) (preserves_rescale hα hβ hαβ x)
      (hsm.mdifferentiableAt (by simp)) (hr.mdifferentiableAt (by simp))
  · rw [image_comp, AnnulusExtension.rescale_image hα hβ hαβ hu0 hu1, sub_add_cancel]

/-- The curve of a Dehn twist may be moved inside the annulus: the class of the twist of an
embedded annulus `e` is a Dehn twist about each parallel circle `e (Circle × {t})`,
`0 < t < 1`. -/
theorem isDehnTwist_parallel {e : Circle × Icc (0 : ℝ) 1 → S} {f : diffeoGroup o P}
    (he : IsEmbedding e) (hsm : ContMDiff ((𝓡 1).prod (𝓡∂ 1)) I ∞ e)
    (hor : (circleOrientation.prod (Manifold.Orientation.icc 0 1)).Preserves o e)
    (hP : Disjoint (range e) P)
    (hfe : ∀ p, (f : S ≃ₜ S) (e p) = e (AnnulusTwist.twist 1 p))
    (hfo : ∀ x, x ∉ range e → (f : S ≃ₜ S) x = x) {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    IsDehnTwist o P (e '' {p | (p.2 : ℝ) = t}) (QuotientGroup.mk f) :=
  exists_annulus_core he hsm hor hP hfe hfo ht0 ht1 (u := 1 / 2) (by norm_num) (by norm_num)

end General

/-- Non-example: on the annulus with its core circle marked, no mapping class is a Dehn twist
about the core circle, since the curve of a Dehn twist avoids the marked points. -/
theorem not_isDehnTwist_annulus_core_marked
    (φ : Mod (circleOrientation.prod (Manifold.Orientation.icc 0 1))
      ({p | (p.2 : ℝ) = 1 / 2} : Set (Circle × Icc (0 : ℝ) 1))) :
    ¬ IsDehnTwist (circleOrientation.prod (Manifold.Orientation.icc 0 1))
      {p | (p.2 : ℝ) = 1 / 2} {p | (p.2 : ℝ) = 1 / 2} φ := by
  intro h
  have hx : ((1 : Circle), (⟨1 / 2, by norm_num, by norm_num⟩ : Icc (0 : ℝ) 1)) ∈
      ({p | (p.2 : ℝ) = 1 / 2} : Set (Circle × Icc (0 : ℝ) 1)) := rfl
  exact (disjoint_of_isDehnTwist h).le_bot ⟨hx, hx⟩

/-- Non-example: on the annulus with every point off the core circle marked, no mapping class is
a Dehn twist about the core circle, although the core circle avoids the marked points: a Dehn twist
needs a whole annular neighbourhood of its curve free of marked points. -/
theorem not_isDehnTwist_annulus_off_core_marked
    (φ : Mod (circleOrientation.prod (Manifold.Orientation.icc 0 1))
      ({p | (p.2 : ℝ) ≠ 1 / 2} : Set (Circle × Icc (0 : ℝ) 1))) :
    ¬ IsDehnTwist (circleOrientation.prod (Manifold.Orientation.icc 0 1))
      {p | (p.2 : ℝ) ≠ 1 / 2} {p | (p.2 : ℝ) = 1 / 2} φ := by
  rintro ⟨e, f, he, -, -, hP, hc, -⟩
  have h : e (1, ⟨0, by norm_num, by norm_num⟩) ∈
      e '' {p : Circle × Icc (0 : ℝ) 1 | (p.2 : ℝ) = 1 / 2} := by
    rw [hc]
    by_contra hne
    exact hP.le_bot ⟨mem_range_self _, hne⟩
  obtain ⟨q, hq, hqe⟩ := h
  rw [he.injective hqe] at hq
  norm_num [mem_ofPred_eq] at hq

/-! ### The torus: a second curve, the braid relation, marked points -/

/-- The Dehn twist about a circle `{z₀} × Circle` of the torus, obtained from the twist about
`Circle × {z₀⁻¹}` through the quarter turn `(z, w) ↦ (w⁻¹, z)`: it is the mapping class of
`(z, w) ↦ (z, z⁻¹ * w)`, with matrix rows `(1, 0)` and `(-1, 1)`. -/
theorem isDehnTwist_torus_snd (z₀ : Circle) :
    IsDehnTwist torusOrientation (∅ : Set (Circle × Circle)) (range fun w : Circle => (z₀, w))
      (Torus.modHom torusOrientation (shearMatrixSnd (-1))) := by
  have h := isDehnTwist_conj (isDehnTwist_torus z₀⁻¹)
    (Torus.slDiffeo torusOrientation Torus.quarterTurnMatrix)
  have himg : ((Torus.slDiffeo torusOrientation Torus.quarterTurnMatrix :
      diffeoGroup torusOrientation (∅ : Set (Circle × Circle))) :
        Circle × Circle ≃ₜ Circle × Circle) '' (range fun z : Circle => (z, z₀⁻¹)) =
      range fun w : Circle => (z₀, w) := by
    rw [← range_comp]
    congr 1
    funext z
    simp [Torus.slDiffeo_quarterTurnMatrix_apply]
  have hcls : (QuotientGroup.mk (Torus.slDiffeo torusOrientation Torus.quarterTurnMatrix) :
        Mod torusOrientation (∅ : Set (Circle × Circle))) *
      Torus.modHom torusOrientation Torus.twistMatrix *
      (QuotientGroup.mk (Torus.slDiffeo torusOrientation Torus.quarterTurnMatrix) :
        Mod torusOrientation (∅ : Set (Circle × Circle)))⁻¹ =
      Torus.modHom torusOrientation (shearMatrixSnd (-1)) := by
    rw [← Torus.modHom_apply, ← map_inv, ← map_mul, ← map_mul, quarterTurnMatrix_mul_twistMatrix]
  rw [himg, hcls] at h
  exact h

/-- The braid relation: the Dehn twists `α` about `Circle × {1}` and `β` about `{1} × Circle`,
two curves of the torus which cross once, satisfy `α β α = β α β`, and they do not commute. -/
theorem exists_isDehnTwist_torus_braid :
    ∃ α β : Mod torusOrientation (∅ : Set (Circle × Circle)),
      IsDehnTwist torusOrientation ∅ (range fun z : Circle => (z, (1 : Circle))) α ∧
      IsDehnTwist torusOrientation ∅ (range fun w : Circle => ((1 : Circle), w)) β ∧
      α * β * α = β * α * β ∧ α * β ≠ β * α := by
  refine ⟨_, _, isDehnTwist_torus 1, isDehnTwist_torus_snd 1, ?_, ?_⟩
  · rw [← map_mul, ← map_mul, ← map_mul, ← map_mul, twistMatrix_braid]
  · rw [← map_mul, ← map_mul]
    intro h
    exact twistMatrix_not_commute (Torus.modHom_injective torusOrientation h)

/-- With a marked point: on the torus with the point `(1, exp (i π))` marked, there is a Dehn
twist about the circle `Circle × {1}`, which stays away from the marked point. -/
theorem exists_isDehnTwist_torus_marked :
    ∃ φ : Mod torusOrientation ({((1 : Circle), Circle.exp Real.pi)} : Set (Circle × Circle)),
      IsDehnTwist torusOrientation {((1 : Circle), Circle.exp Real.pi)}
        (range fun z : Circle => (z, (1 : Circle))) φ := by
  obtain ⟨f, hf1, hf2, -⟩ := exists_twist_band 1 0
  have hx : ((1 : Circle), Circle.exp Real.pi) ∉ range (band 0) := by
    rintro ⟨p, hp⟩
    have h2 : Circle.exp (0 + (p.2 : ℝ) - 1 / 2) = Circle.exp Real.pi := congrArg Prod.snd hp
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h2
    have hpi : 3 < Real.pi := Real.pi_gt_three
    have hp2 := p.2.2
    rcases lt_or_ge m 0 with hlt | hge
    · have h3 : (m : ℝ) ≤ -1 := by exact_mod_cast (by omega : m ≤ -1)
      nlinarith [hp2.1, hp2.2]
    · have h3 : (0 : ℝ) ≤ m := by exact_mod_cast hge
      nlinarith [hp2.1, hp2.2]
  have hfx : (f : Circle × Circle ≃ₜ Circle × Circle) ((1 : Circle), Circle.exp Real.pi) =
      ((1 : Circle), Circle.exp Real.pi) := hf2 _ hx
  have hmem : (f : Circle × Circle ≃ₜ Circle × Circle) ∈ diffeoGroup torusOrientation
      ({((1 : Circle), Circle.exp Real.pi)} : Set (Circle × Circle)) :=
    ⟨f.2.1, by
      change (f : Circle × Circle ≃ₜ Circle × Circle) '' {((1 : Circle), Circle.exp Real.pi)} = _
      rw [image_singleton, hfx]⟩
  refine ⟨QuotientGroup.mk ⟨f, hmem⟩, band 0, ⟨f, hmem⟩, isEmbedding_band 0, contMDiff_band 0,
    preserves_band 0, disjoint_singleton_right.2 hx, ?_, fun p => ?_, hf2, rfl⟩
  · rw [band_image_core, Circle.exp_zero]
  · have h := hf1 p
    rwa [Int.cast_one] at h

/-! ### Handedness: the torus value determines the definition -/

/-- Handedness, the converse of `isDehnTwist_torus`: on the torus with its product orientation,
if the mapping class of a matrix is a Dehn twist about `Circle × {1}`, whatever the annular
neighbourhood, the matrix has rows `(1, 1)` and `(0, 1)`. -/
theorem modHom_eq_twistMatrix_of_isDehnTwist (A : Matrix.SpecialLinearGroup (Fin 2) ℤ)
    (h : IsDehnTwist torusOrientation (∅ : Set (Circle × Circle))
      (range fun z : Circle => (z, (1 : Circle))) (Torus.modHom torusOrientation A)) :
    A = Torus.twistMatrix := by
  obtain ⟨e, f, hemb, hsm, hor, -, hc, hf, hf', hmk⟩ := h
  exact Torus.modHom_eq_twistMatrix_of_oriented_twist hsm hemb.injective hor hc hf hf' hmk

/-- Among the mapping classes of matrices, the Dehn twist about `Circle × {1}` is the class of
the matrix with rows `(1, 1)` and `(0, 1)` and no other. -/
theorem isDehnTwist_torus_modHom_iff (A : Matrix.SpecialLinearGroup (Fin 2) ℤ) :
    IsDehnTwist torusOrientation (∅ : Set (Circle × Circle))
        (range fun z : Circle => (z, (1 : Circle))) (Torus.modHom torusOrientation A) ↔
      A = Torus.twistMatrix :=
  ⟨modHom_eq_twistMatrix_of_isDehnTwist A, fun h => h ▸ isDehnTwist_torus 1⟩

/-- Non-example: the trivial mapping class of the torus is not a Dehn twist about
`Circle × {1}`. -/
theorem not_isDehnTwist_torus_one :
    ¬ IsDehnTwist torusOrientation (∅ : Set (Circle × Circle))
      (range fun z : Circle => (z, (1 : Circle))) 1 := by
  intro h
  rw [← map_one (Torus.modHom torusOrientation)] at h
  have h1 := modHom_eq_twistMatrix_of_isDehnTwist 1 h
  exact Torus.twistMatrix_pow_ne_one one_ne_zero (by rw [pow_one, ← h1])

/-- Non-example (handedness): the inverse of the Dehn twist about `Circle × {1}`, the class of
`(z, w) ↦ (z * w⁻¹, w)`, is the left-handed twist and not a Dehn twist about this circle. -/
theorem not_isDehnTwist_torus_inv :
    ¬ IsDehnTwist torusOrientation (∅ : Set (Circle × Circle))
      (range fun z : Circle => (z, (1 : Circle)))
      (Torus.modHom torusOrientation Torus.twistMatrix)⁻¹ := by
  intro h
  rw [← map_inv] at h
  have h1 := modHom_eq_twistMatrix_of_isDehnTwist _ h
  refine Torus.twistMatrix_pow_ne_one two_ne_zero ?_
  rw [pow_two]
  nth_rewrite 1 [← h1]
  exact inv_mul_cancel _

/-- Non-example (number of turns): the square of the Dehn twist about `Circle × {1}` is not a
Dehn twist about this circle. -/
theorem not_isDehnTwist_torus_sq :
    ¬ IsDehnTwist torusOrientation (∅ : Set (Circle × Circle))
      (range fun z : Circle => (z, (1 : Circle)))
      (Torus.modHom torusOrientation Torus.twistMatrix ^ 2) := by
  intro h
  rw [← map_pow] at h
  have h1 := modHom_eq_twistMatrix_of_isDehnTwist _ h
  refine Torus.twistMatrix_pow_ne_one one_ne_zero ?_
  rw [pow_one]
  have h2 : Torus.twistMatrix * Torus.twistMatrix = Torus.twistMatrix * 1 := by
    rw [mul_one, ← pow_two, h1]
  exact mul_left_cancel h2

/-- Non-example (the curve matters): the Dehn twist about `Circle × {1}` is not a Dehn twist
about the circle `{1} × Circle`; among the classes of matrices, only the matrix with rows
`(1, 0)` and `(-1, 1)` gives a Dehn twist about `{1} × Circle`. -/
theorem isDehnTwist_torus_snd_modHom_iff (A : Matrix.SpecialLinearGroup (Fin 2) ℤ) :
    IsDehnTwist torusOrientation (∅ : Set (Circle × Circle))
        (range fun w : Circle => ((1 : Circle), w)) (Torus.modHom torusOrientation A) ↔
      A = shearMatrixSnd (-1) := by
  constructor
  · intro h
    have h1 := isDehnTwist_conj h (Torus.slDiffeo torusOrientation Torus.quarterTurnMatrix)⁻¹
    have himg : (((Torus.slDiffeo torusOrientation Torus.quarterTurnMatrix)⁻¹ :
        diffeoGroup torusOrientation (∅ : Set (Circle × Circle))) :
          Circle × Circle ≃ₜ Circle × Circle) '' (range fun w : Circle => ((1 : Circle), w)) =
        range fun z : Circle => (z, (1 : Circle)) := by
      have h2 : (range fun w : Circle => ((1 : Circle), w)) =
          ((Torus.slDiffeo torusOrientation Torus.quarterTurnMatrix :
            diffeoGroup torusOrientation (∅ : Set (Circle × Circle))) :
              Circle × Circle ≃ₜ Circle × Circle) ''
            (range fun z : Circle => (z, (1 : Circle))) := by
        rw [← range_comp]
        congr 1
        funext z
        simp [Torus.slDiffeo_quarterTurnMatrix_apply]
      rw [h2, image_image]
      change (fun x => ((Torus.slDiffeo torusOrientation Torus.quarterTurnMatrix :
        diffeoGroup torusOrientation (∅ : Set (Circle × Circle))) :
          Circle × Circle ≃ₜ Circle × Circle).symm _) '' _ = _
      simp
    have hcls : (QuotientGroup.mk (Torus.slDiffeo torusOrientation Torus.quarterTurnMatrix)⁻¹ :
          Mod torusOrientation (∅ : Set (Circle × Circle))) *
        Torus.modHom torusOrientation A *
        (QuotientGroup.mk (Torus.slDiffeo torusOrientation Torus.quarterTurnMatrix)⁻¹ :
          Mod torusOrientation (∅ : Set (Circle × Circle)))⁻¹ =
        Torus.modHom torusOrientation
          (Torus.quarterTurnMatrix⁻¹ * A * Torus.quarterTurnMatrix) := by
      rw [← map_inv (Torus.slDiffeo torusOrientation), ← Torus.modHom_apply, ← map_inv,
        ← map_mul, ← map_mul, inv_inv]
    rw [himg, hcls] at h1
    have h3 := modHom_eq_twistMatrix_of_isDehnTwist _ h1
    rw [← quarterTurnMatrix_mul_twistMatrix, ← h3]
    group
  · rintro rfl
    exact isDehnTwist_torus_snd 1

/-- Non-example (the curve matters): the Dehn twist about `Circle × {1}` is not a Dehn twist
about `{1} × Circle`. -/
theorem not_isDehnTwist_torus_snd_twistMatrix :
    ¬ IsDehnTwist torusOrientation (∅ : Set (Circle × Circle))
      (range fun w : Circle => ((1 : Circle), w))
      (Torus.modHom torusOrientation Torus.twistMatrix) := by
  intro h
  have h1 := (isDehnTwist_torus_snd_modHom_iff _).1 h
  revert h1
  decide

end Surface.DehnTwistSanity
