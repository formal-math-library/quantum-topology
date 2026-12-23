import Canon.Other.Proofs.Lemmas.Manifold.IdealTriangulation.ReturningArc
import Canon.Other.Proofs.Lemmas.Skein.NormalPosition.FacePieces

/-!
# Innermost back pieces

The shadow of a transverse embedded diagram meets the skeleton in finitely many points. Of the
back pieces on a side one with the nearest ends is empty: a piece that starts between its ends
ends there too.

## Main results

* `Canon.IdealTriangulation.IsTransverseTangle.finite_shadow_skeleton`
* `Canon.IdealTriangulation.IsTransverseTangle.exists_isEmptyBackPiece`
-/

noncomputable section

open Set Filter Topology Function
open scoped Manifold ContDiff

namespace Canon

open Skein

/-- The path along a side is affine. -/
lemma sidePath_combination (k : Fin 3) (s s' θ : ℝ) :
    (1 - θ) • sidePath k s + θ • sidePath k s' = sidePath k ((1 - θ) * s + θ * s') := by
  simp only [sidePath]
  module

namespace IdealTriangulation

variable {S : MarkedSurface} {T : IdealTriangulation S} {α : Tangle S.punctured}

/-- Every point of the shadow is at a time between `0` and `1`. -/
lemma exists_time_mem_Icc {x : S.carrier} (hx : x ∈ α.surfaceShadow) :
    ∃ c, ∃ t ∈ Icc (0 : ℝ) 1, t ∈ times c ∧ α.strandShadow c t = x := by
  obtain ⟨c, t, ht, rfl⟩ := mem_surfaceShadow_iff.1 hx
  rcases c with i | i
  · refine ⟨.inl i, Int.fract t, ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩, mem_univ _, ?_⟩
    rw [← α.strandShadow_add_intCast (c := .inl i) (m := ⌊t⌋) (by simp), Int.fract_add_floor]
  · exact ⟨.inr i, t, ht, ht, rfl⟩

namespace IsTransverseTangle

variable (h : T.IsTransverseTangle α)
include h

/-- The shadow meets the skeleton in finitely many points. -/
theorem finite_shadow_skeleton : (α.surfaceShadow ∩ T.skeleton).Finite := by
  refine (finite_iUnion fun c => (h.finite_skeletonTimes c (u := 0) (v := 1) ?_).image
    (α.strandShadow c)).subset fun x hx => ?_
  · rcases c with i | i
    exacts [subset_univ _, subset_rfl]
  obtain ⟨c, t, ht, -, rfl⟩ := exists_time_mem_Icc hx.1
  exact mem_iUnion.2 ⟨c, t, ⟨ht, hx.2⟩, rfl⟩

/-- A piece runs through no point of the triangle twice. -/
lemma injOn_piece (hα : α.IsEmbeddedDiagram) {c : Fin α.numLoops ⊕ Fin α.numArcs} {a b : ℝ}
    {f : Fin T.numFaces} {z : ℝ → EuclideanPlane} (hz : T.IsPiece α c a b f z) :
    InjOn z (Icc a b) := fun x hx y hy e => by
  obtain ⟨-, m, hm, -, rfl, -⟩ := h.eq_piece_of_apply_eq hα hz hz hx hy e
  rw [show (m : ℝ) = 0 by linarith, add_zero]

/-- **An innermost back piece is empty.** -/
theorem exists_isEmptyBackPiece (hα : α.IsEmbeddedDiagram)
    {c₀ : Fin α.numLoops ⊕ Fin α.numArcs} {a₀ b₀ : ℝ} {p : Fin T.numFaces × Fin 3}
    {z₀ : ℝ → EuclideanPlane} (h₀ : T.IsBackPiece α c₀ a₀ b₀ p z₀) :
    ∃ c a b z, T.IsEmptyBackPiece α c a b p z := by
  classical
  obtain ⟨f, k⟩ := p
  set P : Set ℝ := {s | s ∈ Ioo (0 : ℝ) 1 ∧ T.face f (sidePath k s) ∈ α.surfaceShadow}
  have hside : ∀ {s}, s ∈ Ioo (0 : ℝ) 1 → sidePath k s ∈ stdTriangleSide k := fun hs =>
    sidePath_image k ▸ mem_image_of_mem _ hs
  have hP : P.Finite := by
    refine Finite.of_finite_image (f := fun s => T.face f (sidePath k s))
      (h.finite_shadow_skeleton.subset ?_) fun s hs s' hs' e => sidePath_injective k
        ((T.face_side f k).injOn (hside hs.1) (hside hs'.1) e)
    rintro _ ⟨s, hs, rfl⟩
    exact ⟨hs.2, .inr (mem_iUnion.2 ⟨_, (T.face_side f k).mapsTo (hside hs.1)⟩)⟩
  set D : Set (ℝ × ℝ) := {q | (q.1 ∈ P ∧ q.2 ∈ P) ∧
    ∃ c a b z, T.IsBackPiece α c a b (f, k) z ∧ z a = sidePath k q.1 ∧ z b = sidePath k q.2}
  have hends : ∀ {c a b z}, T.IsBackPiece α c a b (f, k) z →
      ∃ s s', (s, s') ∈ D ∧ z a = sidePath k s ∧ z b = sidePath k s' := by
    intro c a b z hz
    have key : ∀ t ∈ Icc a b, z t ∈ stdTriangleSide k → ∃ s, s ∈ P ∧ z t = sidePath k s := by
      intro t ht hk
      obtain ⟨s, hs, e⟩ := (sidePath_image k).symm.subset hk
      refine ⟨s, ⟨hs, ?_⟩, e.symm⟩
      rw [e, hz.face_eq t ht]
      exact mem_surfaceShadow_iff.2 ⟨c, t, hz.subset_times ht, rfl⟩
    obtain ⟨s, hs, e⟩ := key a (left_mem_Icc.2 hz.lt.le) hz.left_side
    obtain ⟨s', hs', e'⟩ := key b (right_mem_Icc.2 hz.lt.le) hz.right_side
    exact ⟨s, s', ⟨⟨hs, hs'⟩, c, a, b, z, hz, e, e'⟩, e, e'⟩
  obtain ⟨s₀, s₀', hD₀, -, -⟩ := hends h₀
  obtain ⟨⟨s, s'⟩, ⟨⟨hsP, hs'P⟩, c, a, b, z, hz, hza, hzb⟩, hmin⟩ :=
    exists_min_image D (fun q => |q.1 - q.2|) ((hP.prod hP).subset fun q hq => hq.1) ⟨_, hD₀⟩
  refine ⟨c, a, b, z, hz, fun w hw hsh => ?_⟩
  have hinj := h.injOn_piece hα hz.toIsPiece
  have hne : s ≠ s' := fun e => hz.lt.ne (hinj (left_mem_Icc.2 hz.lt.le)
    (right_mem_Icc.2 hz.lt.le) (by rw [hza, hzb, e]))
  rw [openSegment_eq_image] at hw
  obtain ⟨θ, ⟨hθ₀, hθ₁⟩, rfl⟩ := hw
  simp only [hza, hzb, sidePath_combination] at hsh
  set r := (1 - θ) * s + θ * s'
  have hr : r ∈ uIoo s s' := by
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · rw [uIoo_of_lt hlt]
      constructor <;> nlinarith
    · rw [uIoo_of_gt hlt]
      constructor <;> nlinarith
  have hI : ∀ {x}, x ∈ uIoo s s' → x ∈ Ioo (0 : ℝ) 1 := fun hx =>
    ⟨(lt_min hsP.1.1 hs'P.1.1).trans hx.1, hx.2.trans (max_lt hsP.1.2 hs'P.1.2)⟩
  have hrP : r ∈ P := ⟨hI hr, hsh⟩
  obtain ⟨d, t, ht, e⟩ := mem_surfaceShadow_iff.1 hsh
  obtain ⟨a', b', v, hv, ht', hvt⟩ :=
    h.exists_piece_at_side ht (p := (f, k)) (hside hrP.1) e.symm
  have hI' : t ∈ Icc a' b' := by
    rcases ht' with rfl | rfl
    exacts [left_mem_Icc.2 hv.lt.le, right_mem_Icc.2 hv.lt.le]
  -- the piece from the point misses the back piece
  have hd : ∀ x ∈ Icc a' b', ∀ y ∈ Icc a b, v x ≠ z y := by
    intro x hx y hy exy
    obtain ⟨-, m, h₁, h₂, -, h₃⟩ := h.eq_piece_of_apply_eq hα hz.toIsPiece hv hy hx exy.symm
    have hends' : ∀ {q}, q = s ∨ q = s' → r ≠ q := by
      intro q hq e
      rcases hq with hq | hq
      exacts [left_notMem_uIoo ((e.trans hq) ▸ hr), right_notMem_uIoo ((e.trans hq) ▸ hr)]
    rcases ht' with rfl | rfl
    · refine hends' (.inl rfl) (sidePath_injective k ?_)
      rw [← hvt, h₁, h₃ a (left_mem_Icc.2 hz.lt.le), hza]
    · refine hends' (.inr rfl) (sidePath_injective k ?_)
      rw [← hvt, h₂, h₃ b (right_mem_Icc.2 hz.lt.le), hzb]
  -- so its other end is between the ends of the back piece
  obtain ⟨t₁, ht₁, hne₁, hv₁⟩ : ∃ t₁, t₁ ∈ Icc a' b' ∧ (t₁ = a' ∧ t = b' ∨ t₁ = b' ∧ t = a') ∧
      ∃ l, v t₁ ∈ stdTriangleSide l := by
    obtain ⟨j, l, hj, hl, -, -⟩ := hv.exists_sides
    rcases ht' with rfl | rfl
    exacts [⟨b', right_mem_Icc.2 hv.lt.le, .inr ⟨rfl, rfl⟩, l, hl⟩,
      ⟨a', left_mem_Icc.2 hv.lt.le, .inl ⟨rfl, rfl⟩, j, hj⟩]
  have hmaps : MapsTo (fun x => t + x * (t₁ - t)) (Icc (0 : ℝ) 1) (Icc a' b') := fun x hx => by
    constructor <;> nlinarith [hx.1, hx.2, hI'.1, hI'.2, ht₁.1, ht₁.2]
  have haff : MapsTo (fun x => a + x * (b - a)) (Icc (0 : ℝ) 1) (Icc a b) := fun x hx => by
    constructor <;> nlinarith [hx.1, hx.2, hz.lt]
  obtain ⟨l, hl⟩ := hv₁
  have hmem := mem_image_sidePath_uIoo_of_disjoint (k := k) hsP.1 hs'P.1
    (u := fun x => z (a + x * (b - a))) (v := fun x => v (t + x * (t₁ - t)))
    (hz.continuousOn.comp (by fun_prop) haff)
    (fun x hx y hy exy => by
      have := hinj (haff hx) (haff hy) exy
      exact mul_right_cancel₀ (sub_pos.2 hz.lt).ne' (by linarith))
    (fun x hx => hz.mapsTo ⟨by nlinarith [hx.1, hz.lt], by nlinarith [hx.2, hz.lt]⟩)
    (by simp [hza]) (by simp [hzb]) (hv.continuousOn.comp (by fun_prop) hmaps)
    (fun x hx => hv.mem_stdTriangle (hmaps hx)) (by simpa [hvt] using mem_image_of_mem _ hr)
    (by simpa using stdTriangleSide_subset_boundary _ hl)
    (fun x hx y hy => hd _ (hmaps hx) _ (haff hy))
  obtain ⟨r₁, hr₁, e₁⟩ := hmem
  simp only [one_mul, add_sub_cancel] at e₁
  have hk₁ : v t₁ ∈ stdTriangleSide k := e₁ ▸ hside (hI hr₁)
  have hr₁P : r₁ ∈ P := ⟨hI hr₁, by
    rw [e₁, hv.face_eq t₁ ht₁]
    exact mem_surfaceShadow_iff.2 ⟨d, t₁, hv.subset_times ht₁, rfl⟩⟩
  have hlt : |r - r₁| < |s - s'| ∧ |r₁ - r| < |s - s'| := by
    obtain ⟨h₁, h₂⟩ := hr
    obtain ⟨h₃, h₄⟩ := hr₁
    rw [abs_lt, abs_lt, ← max_sub_min_eq_abs' s s']
    exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  rcases hne₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact (hmin (r₁, r) ⟨⟨hr₁P, hrP⟩, d, t₁, t, v,
      ⟨hv, hk₁, hvt ▸ hside hrP.1⟩, e₁.symm, hvt⟩).not_gt hlt.2
  · exact (hmin (r, r₁) ⟨⟨hrP, hr₁P⟩, d, t, t₁, v,
      ⟨hv, hvt ▸ hside hrP.1, hk₁⟩, hvt, e₁.symm⟩).not_gt hlt.1

end IsTransverseTangle

end IdealTriangulation

end Canon

end
