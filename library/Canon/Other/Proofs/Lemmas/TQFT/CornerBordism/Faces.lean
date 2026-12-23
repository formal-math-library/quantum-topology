import Canon.Other.Proofs.Lemmas.Manifold.FaceCorner
import Canon.Other.Proofs.Lemmas.TQFT.Bordism.Basic
import Canon.Other.Proofs.TQFT.CornerBordism

/-!
# The faces of a bordism with corners

The bottom and top faces meet a side only at the corners, which lie over the ends of `[0, 1]`
and over the boundary of the bottom or top bordism.
-/

open scoped Manifold ContDiff Topology
open Set Filter Topology Function

noncomputable section

namespace Canon.Bordism

variable {d : ℕ} {X Y : ClosedOrientedManifold d}

/-- A boundary point of a bordism is the zero of one of the two collars. -/
theorem exists_of_isBoundaryPoint (W : Bordism X Y) {w : W.carrier}
    (hw : (collarModel d).IsBoundaryPoint w) :
    (∃ x, W.inCollar (x, 0) = w) ∨ ∃ y, W.outCollar (y, 0) = w := by
  change w ∈ (collarModel d).boundary W.carrier at hw
  rw [W.boundary_eq] at hw
  rcases hw with ⟨⟨x, t⟩, ht, he⟩ | ⟨⟨y, t⟩, ht, he⟩
  · obtain rfl : t = 0 := ht
    exact Or.inl ⟨x, he⟩
  · obtain rfl : t = 0 := ht
    exact Or.inr ⟨y, he⟩

end Canon.Bordism

namespace Canon.CornerBordism

open Canon.Manifold

variable {d : ℕ} {X Y : ClosedOrientedManifold d} {W W' : Bordism X Y} (M : CornerBordism W W')

theorem botCollar_inCollar_zero (x : X.carrier) :
    M.botCollar (W.inCollar (x, 0), 0) = M.inSide ((x, ⟨0, by norm_num⟩), 0) := by
  rw [(M.botCollar_inCollar x).self_of_nhds, cylinderCollarBot_zero]

theorem botCollar_outCollar_zero (y : Y.carrier) :
    M.botCollar (W.outCollar (y, 0), 0) = M.outSide ((y, ⟨0, by norm_num⟩), 0) := by
  rw [(M.botCollar_outCollar y).self_of_nhds, cylinderCollarBot_zero]

theorem topCollar_inCollar_zero (x : X.carrier) :
    M.topCollar (W'.inCollar (x, 0), 0) = M.inSide ((x, ⟨1, by norm_num⟩), 0) := by
  rw [(M.topCollar_inCollar x).self_of_nhds, cylinderCollarTop_zero]

theorem topCollar_outCollar_zero (y : Y.carrier) :
    M.topCollar (W'.outCollar (y, 0), 0) = M.outSide ((y, ⟨1, by norm_num⟩), 0) := by
  rw [(M.topCollar_outCollar y).self_of_nhds, cylinderCollarTop_zero]

/-- The bottom meets the side over the source only at the bottom corner. -/
theorem botCollar_eq_inSide {w : W.carrier} {x : X.carrier} {u : Icc (0 : ℝ) 1}
    (h : M.botCollar (w, 0) = M.inSide ((x, u), 0)) :
    (u : ℝ) = 0 ∧ w = W.inCollar (x, 0) := by
  have hu : (u : ℝ) = 0 := by
    refine eq_zero_of_face_meets_side (J := collarModel d) (K := 𝓡 d) (f := M.botCollar)
      (g := M.inSide) M.isLocalDiffeomorph_botCollar M.isLocalDiffeomorph_inSide
      (fun a z he ↦ disjoint_left.1 M.disjoint_faces ⟨_, rfl⟩
        ⟨_, (M.topCollar_inCollar_zero z).trans he.symm⟩) ?_ h
    intro a z v ha he
    rcases W.exists_of_isBoundaryPoint ha with ⟨x', rfl⟩ | ⟨y', rfl⟩
    · rw [M.botCollar_inCollar_zero] at he
      obtain ⟨⟨-, rfl⟩, -⟩ :=
        Prod.ext_iff.1 (M.isOpenEmbedding_inSide.injective he) |>.imp_left Prod.ext_iff.1
      rfl
    · rw [M.botCollar_outCollar_zero] at he
      exact absurd ⟨_, he⟩ (disjoint_left.1 M.disjoint_sides ⟨_, rfl⟩)
  refine ⟨hu, ?_⟩
  obtain rfl : u = ⟨0, by norm_num⟩ := Subtype.ext hu
  rw [← M.botCollar_inCollar_zero] at h
  exact congrArg Prod.fst (M.isOpenEmbedding_botCollar.injective h)

/-- The bottom meets the side over the target only at the bottom corner. -/
theorem botCollar_eq_outSide {w : W.carrier} {y : Y.carrier} {u : Icc (0 : ℝ) 1}
    (h : M.botCollar (w, 0) = M.outSide ((y, u), 0)) :
    (u : ℝ) = 0 ∧ w = W.outCollar (y, 0) := by
  have hu : (u : ℝ) = 0 := by
    refine eq_zero_of_face_meets_side (J := collarModel d) (K := 𝓡 d) (f := M.botCollar)
      (g := M.outSide) M.isLocalDiffeomorph_botCollar M.isLocalDiffeomorph_outSide
      (fun a z he ↦ disjoint_left.1 M.disjoint_faces ⟨_, rfl⟩
        ⟨_, (M.topCollar_outCollar_zero z).trans he.symm⟩) ?_ h
    intro a z v ha he
    rcases W.exists_of_isBoundaryPoint ha with ⟨x', rfl⟩ | ⟨y', rfl⟩
    · rw [M.botCollar_inCollar_zero] at he
      exact absurd ⟨_, he⟩ (disjoint_right.1 M.disjoint_sides ⟨_, rfl⟩)
    · rw [M.botCollar_outCollar_zero] at he
      obtain ⟨⟨-, rfl⟩, -⟩ :=
        Prod.ext_iff.1 (M.isOpenEmbedding_outSide.injective he) |>.imp_left Prod.ext_iff.1
      rfl
  refine ⟨hu, ?_⟩
  obtain rfl : u = ⟨0, by norm_num⟩ := Subtype.ext hu
  rw [← M.botCollar_outCollar_zero] at h
  exact congrArg Prod.fst (M.isOpenEmbedding_botCollar.injective h)

/-- A side with its parameter reversed. -/
theorem isLocalDiffeomorph_flip {Z : ClosedOrientedManifold d} {g : Z.SideCollar → M.carrier}
    (hg : IsLocalDiffeomorph (cornerModel d) (cornerModel d) ∞ g) :
    IsLocalDiffeomorph (cornerModel d) (cornerModel d) ∞
      (fun p : Z.SideCollar ↦ g ((p.1.1, intervalFlip p.1.2), p.2)) :=
  hg.comp (((Diffeomorph.refl (𝓡 d) Z.carrier ∞).isLocalDiffeomorph.prodMap
    intervalFlip.isLocalDiffeomorph).prodMap
      (Diffeomorph.refl (𝓡∂ 1) (EuclideanHalfSpace 1) ∞).isLocalDiffeomorph)

/-- The top meets the side over the source only at the top corner. -/
theorem topCollar_eq_inSide {w : W'.carrier} {x : X.carrier} {u : Icc (0 : ℝ) 1}
    (h : M.topCollar (w, 0) = M.inSide ((x, u), 0)) :
    (u : ℝ) = 1 ∧ w = W'.inCollar (x, 0) := by
  have hflip : (intervalFlip ⟨1, by norm_num⟩ : Icc (0 : ℝ) 1) = ⟨0, by norm_num⟩ :=
    Subtype.ext (by simp)
  have hu' : (intervalFlip u : ℝ) = 0 := by
    refine eq_zero_of_face_meets_side (J := collarModel d) (K := 𝓡 d) (f := M.topCollar)
      (g := fun p ↦ M.inSide ((p.1.1, intervalFlip p.1.2), p.2)) M.isLocalDiffeomorph_topCollar
      (M.isLocalDiffeomorph_flip M.isLocalDiffeomorph_inSide) (fun a z he ↦ ?_) ?_
      (a := w) (y := x) (u := intervalFlip u) (by simpa using h)
    · simp only [hflip] at he
      exact disjoint_right.1 M.disjoint_faces ⟨_, he⟩ ⟨_, M.botCollar_inCollar_zero z⟩
    intro a z v ha he
    rcases W'.exists_of_isBoundaryPoint ha with ⟨x', rfl⟩ | ⟨y', rfl⟩
    · rw [M.topCollar_inCollar_zero] at he
      have h1 := congrArg (fun p ↦ ((p.1.2 : Icc (0 : ℝ) 1) : ℝ))
        (M.isOpenEmbedding_inSide.injective he)
      simp only [coe_intervalFlip_apply] at h1
      linarith
    · rw [M.topCollar_outCollar_zero] at he
      exact absurd ⟨_, he⟩ (disjoint_left.1 M.disjoint_sides ⟨_, rfl⟩)
  rw [coe_intervalFlip_apply] at hu'
  have hu : (u : ℝ) = 1 := by linarith
  refine ⟨hu, ?_⟩
  obtain rfl : u = ⟨1, by norm_num⟩ := Subtype.ext hu
  rw [← M.topCollar_inCollar_zero] at h
  exact congrArg Prod.fst (M.isOpenEmbedding_topCollar.injective h)

/-- The top meets the side over the target only at the top corner. -/
theorem topCollar_eq_outSide {w : W'.carrier} {y : Y.carrier} {u : Icc (0 : ℝ) 1}
    (h : M.topCollar (w, 0) = M.outSide ((y, u), 0)) :
    (u : ℝ) = 1 ∧ w = W'.outCollar (y, 0) := by
  have hflip : (intervalFlip ⟨1, by norm_num⟩ : Icc (0 : ℝ) 1) = ⟨0, by norm_num⟩ :=
    Subtype.ext (by simp)
  have hu' : (intervalFlip u : ℝ) = 0 := by
    refine eq_zero_of_face_meets_side (J := collarModel d) (K := 𝓡 d) (f := M.topCollar)
      (g := fun p ↦ M.outSide ((p.1.1, intervalFlip p.1.2), p.2)) M.isLocalDiffeomorph_topCollar
      (M.isLocalDiffeomorph_flip M.isLocalDiffeomorph_outSide) (fun a z he ↦ ?_) ?_
      (a := w) (y := y) (u := intervalFlip u) (by simpa using h)
    · simp only [hflip] at he
      exact disjoint_right.1 M.disjoint_faces ⟨_, he⟩ ⟨_, M.botCollar_outCollar_zero z⟩
    intro a z v ha he
    rcases W'.exists_of_isBoundaryPoint ha with ⟨x', rfl⟩ | ⟨y', rfl⟩
    · rw [M.topCollar_inCollar_zero] at he
      exact absurd ⟨_, he⟩ (disjoint_right.1 M.disjoint_sides ⟨_, rfl⟩)
    · rw [M.topCollar_outCollar_zero] at he
      have h1 := congrArg (fun p ↦ ((p.1.2 : Icc (0 : ℝ) 1) : ℝ))
        (M.isOpenEmbedding_outSide.injective he)
      simp only [coe_intervalFlip_apply] at h1
      linarith
  rw [coe_intervalFlip_apply] at hu'
  have hu : (u : ℝ) = 1 := by linarith
  refine ⟨hu, ?_⟩
  obtain rfl : u = ⟨1, by norm_num⟩ := Subtype.ext hu
  rw [← M.topCollar_outCollar_zero] at h
  exact congrArg Prod.fst (M.isOpenEmbedding_topCollar.injective h)

end Canon.CornerBordism
