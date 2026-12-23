import Canon.Other.Proofs.Lemmas.Skein.MarkedDisc.Resolution
import Canon.Other.Proofs.Lemmas.Skein.MullerTrace.SpineDiagram

/-!
# The crossing of the two diagonals and its resolution

In a smooth quadrilateral the two diameters on the spine are the common edge and the other
diagonal, crossing once at the centre. In the window at the centre the two pairs of smoothed arcs
resolve this crossing, the window's first axis lying along the common edge.

## Main definitions

* `Canon.IdealTriangulation.IsSmoothQuad.crossSpine`,
  `Canon.IdealTriangulation.IsSmoothQuad.smoothSpine`

## Main results

* `Canon.IdealTriangulation.IsSmoothQuad.isResolution_spine`
-/

noncomputable section

open Set Metric Filter
open scoped Manifold ContDiff Topology

namespace Canon

open MarkedSurface IdealTriangulation discSurface SmoothDisc

namespace discSurface

/-- The half axes at the ends of the two diameters. -/
def crossEnd : Fin 2 → Bool → Fin 4 :=
  ![fun b => bif b then 0 else 2, fun b => bif b then 1 else 3]

lemma isSpineArc_cross : ∀ i : Fin 2, IsSpineArc (![hLine, vLine] i) (crossEnd i) :=
  Fin.forall_fin_two.2 ⟨isSpineArc_hLine, isSpineArc_vLine⟩

lemma crossEnd_injective : Function.Injective (Function.uncurry crossEnd) := by
  rintro ⟨i, a⟩ ⟨j, b⟩ h
  fin_cases i <;> fin_cases j <;> cases a <;> cases b <;> simp [crossEnd] at h ⊢

lemma isSpineArc_smoothing {η : ℝ} (hη : η = 1 ∨ η = -1) :
    ∀ i : Fin 2, IsSpineArc (![smoothArc η 1, smoothArc η (-1)] i)
      (![smoothEnd η 1, smoothEnd η (-1)] i) :=
  Fin.forall_fin_two.2
    ⟨isSpineArc_smoothArc hη (.inl rfl), isSpineArc_smoothArc hη (.inr rfl)⟩

lemma smoothEnd_injective {η : ℝ} (hη : η = 1 ∨ η = -1) :
    Function.Injective (Function.uncurry ![smoothEnd η 1, smoothEnd η (-1)]) := by
  rintro ⟨i, a⟩ ⟨j, b⟩ h
  rcases hη with rfl | rfl <;> fin_cases i <;> fin_cases j <;> cases a <;> cases b <;>
    simp [smoothEnd, not_lt.2 (zero_le_one (α := ℝ))] at h ⊢

/-- The window at the centre maps the square into the disc of radius `9 / 10`. -/
lemma norm_compress_le_of_mem_modelSquare {v : EuclideanSpace ℝ (Fin 2)} (hv : v ∈ modelSquare) :
    ‖compress v‖ ≤ 9 / 10 := by
  have hC := one_sub_compress_sq v
  rw [inv_pow, Real.sq_sqrt (by positivity)] at hC
  have h0 := abs_lt.1 (hv 0)
  have h1 := abs_lt.1 (hv 1)
  have hN : 1 + v 0 ^ 2 + v 1 ^ 2 ≤ 3 := by nlinarith
  have hinv : (3 : ℝ)⁻¹ ≤ (1 + v 0 ^ 2 + v 1 ^ 2)⁻¹ := inv_anti₀ (by positivity) hN
  rw [← sq_le_sq₀ (norm_nonneg _) (by norm_num), norm_sq_plane]
  norm_num at hinv ⊢
  linarith

end discSurface

namespace IdealTriangulation

variable {S : MarkedSurface}

/-- The window of the surface at the centre of the quadrilateral. -/
def quadWindow (Φ : ℝ × ℝ → S.carrier) (v : EuclideanSpace ℝ (Fin 2)) : S.carrier :=
  Φ (planePair (compress v))

/-- In the square the window is the centre window of the disc followed by the spine map. -/
lemma spineMap_centerWindow {Φ : ℝ × ℝ → S.carrier} {g : Fin 4 → ℝ → S.carrier}
    {v : EuclideanSpace ℝ (Fin 2)} (hv : v ∈ modelSquare) :
    spineMap Φ g (centerWindow v).val = quadWindow Φ v := by
  rw [val_centerWindow, spineMap, if_pos (norm_compress_le_of_mem_modelSquare hv)]
  rfl

namespace IsSmoothQuad

variable {T : IdealTriangulation S} {f₁ f₂ : Fin T.numFaces} {k₁ k₂ : Fin 3}
  {Φ : ℝ × ℝ → S.carrier} (hQ : T.IsSmoothQuad f₁ k₁ f₂ k₂ Φ) (hne : f₁ ≠ f₂)
  (h : T.side f₁ k₁ = T.side f₂ k₂) (hb : S.BoundaryMarked) {g : Fin 4 → ℝ → S.carrier}
  (hg : StraightenedEnds (quadRadius Φ) (9 / 10) (quadCore Φ) g)

/-- The common edge and the other diagonal on the spine. -/
def crossSpine : CurveDiagram S :=
  hQ.spineDiagram hne h hb hg (n := 2) isSpineArc_cross crossEnd_injective crossDiagram_isPlane

/-- The two smoothed pairs of sides on the spine; for `η = 1` they are north-west and
south-east. -/
def smoothSpine {η : ℝ} (hη : η = 1 ∨ η = -1) : CurveDiagram S :=
  hQ.spineDiagram hne h hb hg (n := 2) (isSpineArc_smoothing hη) (smoothEnd_injective hη)
    (smoothing_isPlane η hη)

include hQ hne h in
/-- The window at the centre is a planar window. -/
theorem isPlanarWindow_quadWindow : IsPlanarWindow S (quadWindow Φ) := by
  refine ⟨fun v => ?_, fun v w e => compress_injective ?_, fun z => ⟨?_, ?_, ?_⟩⟩
  · exact (hQ.contMDiffAt_quadPoint (norm_compress_lt v)).1.comp v
      contDiff_compress.contMDiff.contMDiffAt
  · exact hQ.injOn_quadPoint (mem_ball_zero_iff.2 (norm_compress_lt v))
      (mem_ball_zero_iff.2 (norm_compress_lt w)) e
  · exact hQ.mem_interior hne h (planePair_mem_seamDisc (norm_compress_lt z))
  · exact hQ.notMem_marked (planePair_mem_seamDisc (norm_compress_lt z))
  · have hd : HasFDerivAt (fun v => planePair (compress v))
        (planePair.comp (fderiv ℝ compress z)) z :=
      planePair.hasFDerivAt.comp z ((contDiff_compress.differentiable (by simp)) z).hasFDerivAt
    have hΦ := (hQ.contMDiffOn.contMDiffAt
      (isOpen_seamDisc.mem_nhds (planePair_mem_seamDisc (norm_compress_lt z)))).mdifferentiableAt
      (by simp : (∞ : WithTop ℕ∞) ≠ 0)
    show MarkedSurface.IsPositiveFrame _
      (mfderiv _ _ (Φ ∘ fun v => planePair (compress v)) z _)
      (mfderiv _ _ (Φ ∘ fun v => planePair (compress v)) z _)
    rw [(hΦ.hasMFDerivAt.comp z hd.hasMFDerivAt).mfderiv]
    refine hQ.isPositiveFrame_comp (planePair_mem_seamDisc (norm_compress_lt z)) _ ?_
    have hc := cross_fderiv_compress z (EuclideanSpace.single 0 1) (EuclideanSpace.single 1 1)
    simp only [SmoothDisc.cross] at hc
    simp only [ContinuousLinearMap.comp_apply, planePair_apply]
    rw [hc]
    simp only [PiLp.single_apply]
    norm_num
    positivity

include hQ in
/-- The derivative of the window at its centre along an axis. -/
lemma mfderiv_quadWindow_zero (e : EuclideanSpace ℝ (Fin 2)) :
    mfderiv (𝓡 2) (𝓡∂ 2) (quadWindow Φ) 0 e =
      mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) Φ (planePair (compress 0)) (planePair e) := by
  have hd : HasFDerivAt (fun v => planePair (compress v))
      (planePair.comp (fderiv ℝ compress 0)) 0 :=
    planePair.hasFDerivAt.comp (0 : EuclideanSpace ℝ (Fin 2))
      ((contDiff_compress.differentiable (by simp)) 0).hasFDerivAt
  have hΦ := (hQ.contMDiffOn.contMDiffAt
    (isOpen_seamDisc.mem_nhds (planePair_mem_seamDisc (norm_compress_lt 0)))).mdifferentiableAt
    (by simp : (∞ : WithTop ℕ∞) ≠ 0)
  show mfderiv _ _ (Φ ∘ fun v => planePair (compress v)) 0 e = _
  rw [(hΦ.hasMFDerivAt.comp (0 : EuclideanSpace ℝ (Fin 2)) hd.hasMFDerivAt).mfderiv]
  refine congrArg (fun v => mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) Φ (planePair (compress 0)) (planePair v))
    ((fderiv_compress 0 e).trans ?_)
  refine plane_ext ?_ ?_ <;> simp

section Image

variable {n : ℕ} {c : Fin n → ℝ → EuclideanSpace ℝ (Fin 2)} {k : Fin n → Bool → Fin 4}
  (hc : ∀ i, IsSpineArc (c i) (k i)) (hk : Function.Injective (Function.uncurry k))
  (hp : IsPlaneMulticurve cardinalPoints (fun _ => true) c)

include hQ hne h hb hg hc hk hp

/-- The points of a diagram on the spine come from those of the plane arcs. -/
lemma image_spineDiagram : (hQ.spineDiagram hne h hb hg hc hk hp).image =
    (fun x : SmoothDisc => spineMap Φ g x.val) ''
      (diagram cardinalPoints (fun _ => true) c hp).image := by
  ext y
  constructor
  · intro hy
    obtain ⟨i, t, ht, rfl⟩ : ∃ (i : Fin n), ∃ t ∈ Icc (0 : ℝ) 1, spineMap Φ g (c i t) = y := by
      obtain ⟨i, hi⟩ := mem_iUnion.1 hy
      exact ⟨i, hi⟩
    refine ⟨clamp (c i t), (image_diagram hp _).2 ⟨i, t, ht, ?_⟩, ?_⟩
    · exact (val_clamp ((hc i).norm_le_one ht)).symm
    · simp only [val_clamp ((hc i).norm_le_one ht)]
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨i, t, ht, e⟩ := (image_diagram hp x).1 hx
    exact mem_iUnion.2 ⟨i, t, ht, congrArg (spineMap Φ g) e⟩

omit hk hne h hb in
/-- A point of the plane arcs over a point of the square is that point. -/
lemma eq_of_spineMap_eq_window {x : SmoothDisc}
    (hx : x ∈ (diagram cardinalPoints (fun _ => true) c hp).image)
    {v : EuclideanSpace ℝ (Fin 2)} (hv : v ∈ modelSquare)
    (e : spineMap Φ g x.val = spineMap Φ g (centerWindow v).val) : x = centerWindow v := by
  obtain ⟨i, t, ht, he⟩ := (image_diagram hp x).1 hx
  rcases mem_innerDomain_or_eq_endParam (c := true) ht with ht' | ⟨-, b, rfl⟩
  · refine SmoothDisc.val_injective (hQ.spineMap_injOn hg (he ▸ (hc i).mem_spineSet ht')
      (.inl ?_) e)
    rw [mem_closedBall_zero_iff, val_centerWindow]
    exact norm_compress_le_of_mem_modelSquare hv
  · exfalso
    rw [spineMap_centerWindow hv, ← he, spine_apply_end hg (hc i) b] at e
    exact hQ.notMem_marked (planePair_mem_seamDisc (norm_compress_lt v))
      (show quadWindow Φ v ∈ S.marked from e ▸ hQ.corner_mem_marked (k i b))

/-- In the square of the window a diagram on the spine is the plane diagram. -/
lemma image_spineDiagram_inter {A : Set (EuclideanSpace ℝ (Fin 2))}
    (hA : (diagram cardinalPoints (fun _ => true) c hp).image ∩ centerWindow '' modelSquare =
      centerWindow '' (A ∩ modelSquare)) :
    (hQ.spineDiagram hne h hb hg hc hk hp).image ∩ quadWindow Φ '' modelSquare =
      quadWindow Φ '' (A ∩ modelSquare) := by
  rw [hQ.image_spineDiagram hne h hb hg hc hk hp]
  ext y
  constructor
  · rintro ⟨⟨x, hx, rfl⟩, v, hv, e⟩
    rw [← spineMap_centerWindow (g := g) hv] at e
    obtain rfl := hQ.eq_of_spineMap_eq_window hg hc hp hx hv e.symm
    obtain ⟨w, hw, hwe⟩ := hA.le ⟨hx, mem_image_of_mem _ hv⟩
    refine ⟨w, hw, ?_⟩
    rw [← spineMap_centerWindow (g := g) hw.2, hwe]
  · rintro ⟨v, hv, rfl⟩
    exact ⟨⟨centerWindow v, (hA.ge (mem_image_of_mem _ hv)).1, spineMap_centerWindow hv.2⟩,
      mem_image_of_mem _ hv.2⟩

/-- Diagrams on the spine with the same plane points outside the square agree there. -/
lemma image_spineDiagram_diff {m : ℕ} {d : Fin m → ℝ → EuclideanSpace ℝ (Fin 2)}
    {l : Fin m → Bool → Fin 4} (hd : ∀ i, IsSpineArc (d i) (l i))
    (hl : Function.Injective (Function.uncurry l))
    (hq : IsPlaneMulticurve cardinalPoints (fun _ => true) d)
    (he : (diagram cardinalPoints (fun _ => true) c hp).image \ centerWindow '' modelSquare =
      (diagram cardinalPoints (fun _ => true) d hq).image \ centerWindow '' modelSquare) :
    (hQ.spineDiagram hne h hb hg hc hk hp).image \ quadWindow Φ '' modelSquare =
      (hQ.spineDiagram hne h hb hg hd hl hq).image \ quadWindow Φ '' modelSquare := by
  rw [hQ.image_spineDiagram hne h hb hg hc hk hp, hQ.image_spineDiagram hne h hb hg hd hl hq]
  ext y
  constructor <;> rintro ⟨⟨x, hx, rfl⟩, hy⟩ <;>
    have hxW : x ∉ centerWindow '' modelSquare := fun ⟨v, hv, hve⟩ =>
      hy ⟨v, hv, (spineMap_centerWindow (g := g) hv).symm.trans (hve ▸ rfl)⟩
  · exact ⟨⟨x, (he.le ⟨hx, hxW⟩).1, rfl⟩, hy⟩
  · exact ⟨⟨x, (he.ge ⟨hx, hxW⟩).1, rfl⟩, hy⟩

end Image

include hQ hne h hb hg in
/-- The crossing of the diagonals is resolved by the two pairs of sides. -/
theorem isResolution_spine : CurveDiagram.IsResolution (quadWindow Φ)
    (hQ.crossSpine hne h hb hg) (hQ.smoothSpine hne h hb hg (η := 1) (.inl rfl))
    (hQ.smoothSpine hne h hb hg (η := -1) (.inr rfl)) :=
  ⟨hQ.isPlanarWindow_quadWindow hne h,
    hQ.image_spineDiagram_inter hne h hb hg _ _ _ image_cross_inter,
    hQ.image_spineDiagram_inter hne h hb hg _ _ _ ((image_smoothing_inter (.inl rfl)).trans
      (congrArg (fun A => centerWindow '' (A ∩ modelSquare)) setOf_one)),
    hQ.image_spineDiagram_inter hne h hb hg _ _ _ ((image_smoothing_inter (.inr rfl)).trans
      (congrArg (fun A => centerWindow '' (A ∩ modelSquare)) setOf_neg_one)),
    hQ.image_spineDiagram_diff hne h hb hg _ _ _ _ _ _ (image_smoothing_diff (.inl rfl)),
    hQ.image_spineDiagram_diff hne h hb hg _ _ _ _ _ _ (image_smoothing_diff (.inr rfl))⟩

end IsSmoothQuad

end IdealTriangulation

end Canon
