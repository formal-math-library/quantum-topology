import Canon.Other.Proofs.Lemmas.Skein.Stated.Circle
import Canon.Other.Proofs.Lemmas.Skein.Stated.Turnback

/-!
# The models at the edge of the half plane

The half circle is a cap over the empty tangle, and the U-shaped arc with the two mixed states and
the circle of a turnback form a boundary triple, for the standard orientation of the half plane.
-/

noncomputable section

open Set Module
open scoped Manifold ContDiff

namespace Canon.Skein

lemma isPositiveHalfPlaneChart_id :
    IsPositiveHalfPlaneChart (ManifoldOrientation.halfSpace 2) 
      (id : EuclideanHalfSpace 2 → EuclideanHalfSpace 2) := by
  refine ⟨Topology.IsOpenEmbedding.id, contMDiff_id, fun p => ?_⟩
  have hd : differential (𝓡∂ 2) (𝓡∂ 2) (id : EuclideanHalfSpace 2 → EuclideanHalfSpace 2) p =
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) := mfderiv_id
  simp only [hd, ContinuousLinearMap.coe_id', id_eq]
  exact (isPositiveFrame_pair (g := fun j => EuclideanSpace.single j (1 : ℝ)) rfl rfl).2
    (by simp [SmoothDisc.cross])

lemma column_half (p : EuclideanSpace ℝ (Fin 3)) :
    (⟨column (id ∘ halfPlanePoint) (1 / 2) (1 / 2) p, ((0 : EuclideanSpace ℝ (Fin 2)),
      (1 / 2 : ℝ))⟩ : FramedPoint (EuclideanHalfSpace 2)) =
      verticalPoint (p 0) (p 1) (1 / 2 + 1 / 2 * p 2) (1 / 2) := by
  refine framedPoint_ext (Prod.ext (Subtype.ext ?_) rfl) rfl
  ext i
  fin_cases i <;> rfl

lemma support_single (x : StatedTangle (EuclideanHalfSpace 2)) (hl : x.numLoops = 0)
    (b : ℝ → FramedPoint (EuclideanHalfSpace 2))
    (hn : x.numArcs = 1) (hb : ∀ i, x.arc i = b) : x.support = b '' Icc 0 1 := by
  ext q
  simp only [Tangle.support, mem_union, mem_iUnion]
  constructor
  · rintro (⟨i, -⟩ | ⟨i, hi⟩)
    · exact absurd i.isLt (by omega)
    · rwa [hb i] at hi
  · exact fun hq => .inr ⟨⟨0, by omega⟩, by rwa [hb]⟩

lemma cap_agrees (ε ε' : ℤˣ) :
    AgreesInColumn (id ∘ halfPlanePoint) halfBox (1 / 2) (1 / 2) ∅ ∅ capModel
      {(capHighEnd, ε), (capLowEnd, ε')} (capStated ε ε') := by
  have hπ := Real.pi_pos
  constructor
  · rw [empty_union, support_single _ rfl capBand rfl fun _ => rfl]
    ext q
    constructor
    · rintro ⟨t, ht, rfl⟩
      refine ⟨!₂[Real.sin (Real.pi * t) / 2, -Real.cos (Real.pi * t) / 2,
        Real.cos (Real.pi * t) / 4], ⟨⟨?_, by simp; ring⟩, ?_, fun i => ?_⟩, ?_⟩
      · simp
        nlinarith [Real.sin_sq_add_cos_sq (Real.pi * t)]
      · simp only [Matrix.cons_val_zero]
        exact div_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg hπ.le ht.1)
          (by nlinarith [ht.2])) two_pos.le
      · have h1 := Real.abs_cos_le_one (Real.pi * t)
        have h2 := Real.abs_sin_le_one (Real.pi * t)
        fin_cases i <;> simp [abs_div, abs_neg] <;> linarith
      · show (⟨column (id ∘ halfPlanePoint) (1 / 2) (1 / 2) _, _⟩ :
          FramedPoint (EuclideanHalfSpace 2)) = _
        rw [column_half]
        simp only [capBand, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
        congr 1
        ring
    · rintro ⟨p, ⟨⟨h1, h2⟩, h0, -⟩, rfl⟩
      refine ⟨Real.arccos (-(2 * p 1)) / Real.pi, ⟨div_nonneg (Real.arccos_nonneg _) hπ.le,
        (div_le_one hπ).2 (Real.arccos_le_pi _)⟩, ?_⟩
      show capBand _ = (⟨column (id ∘ halfPlanePoint) (1 / 2) (1 / 2) p, _⟩ :
        FramedPoint (EuclideanHalfSpace 2))
      rw [column_half]
      simp only [capBand, mul_div_cancel₀ _ hπ.ne', Real.sin_arccos]
      rw [Real.cos_arccos (by nlinarith [sq_nonneg (p 0)]) (by nlinarith [sq_nonneg (p 0)]),
        show 1 - (-(2 * p 1)) ^ 2 = (2 * p 0) ^ 2 by nlinarith,
        Real.sqrt_sq (by linarith), h2]
      congr 1 <;> ring
  · have hv : ∀ b : Bool, ((capStated ε ε').endPoint ((⟨0, Nat.one_pos⟩ : Fin 1), b)).proj =
        column (id ∘ halfPlanePoint) (1 / 2) (1 / 2) (cond b capLowEnd capHighEnd) := fun b => by
      have hb := congrArg Bundle.TotalSpace.proj (column_half (cond b capLowEnd capHighEnd))
      refine Eq.trans ?_ hb.symm
      cases b <;>
        simp [Tangle.endPoint, capStated, capTangle, capBand, endTime, capHighEnd, capLowEnd,
          verticalPoint] <;> norm_num
    ext q
    simp only [empty_union, columnEnds, image_pair]
    constructor
    · rintro ⟨⟨i, b⟩, rfl⟩
      obtain rfl : i = (⟨0, Nat.one_pos⟩ : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
      cases b
      exacts [.inl (Prod.ext (hv false) rfl), .inr (Prod.ext (hv true) rfl)]
    · rintro (rfl | rfl)
      exacts [⟨((⟨0, Nat.one_pos⟩ : Fin 1), false), Prod.ext (hv false) rfl⟩,
        ⟨((⟨0, Nat.one_pos⟩ : Fin 1), true), Prod.ext (hv true) rfl⟩]

lemma isCapExtension_capStated (ε ε' : ℤˣ) :
    IsCapExtension (ManifoldOrientation.halfSpace 2) ε ε'
      (StatedTangle.empty (EuclideanHalfSpace 2))
      (capStated ε ε') := by
  refine ⟨id, 1 / 2, 1 / 2, isPositiveHalfPlaneChart_id,
    ⟨by norm_num, by norm_num, by norm_num, ?_⟩, ?_, ?_⟩
  · rw [StatedTangle.support_empty, image_empty]
    exact empty_disjoint _
  · intro k hk
    rw [StatedTangle.support_empty] at hk
    exact hk.elim
  · rw [StatedTangle.support_empty, StatedTangle.statedEnds_empty]
    exact cap_agrees ε ε'

/-- The framed points shared by the U-shaped arc and the circle of the turnback. -/
def sharedPoints : Set (FramedPoint (EuclideanHalfSpace 2)) :=
  columnPiece (id ∘ halfPlanePoint) (1 / 2) (1 / 2) (turnbackModel ∩ {p | 1 ≤ p 0})

lemma columnPiece_half (X Y : Set (EuclideanSpace ℝ (Fin 3))) :
    columnPiece (id ∘ halfPlanePoint) (1 / 2) (1 / 2) X ∪
      columnPiece (id ∘ halfPlanePoint) (1 / 2) (1 / 2) Y = halfColumnPoint '' (X ∪ Y) := by
  rw [columnPiece, columnPiece, ← image_union]
  exact image_congr fun p _ => column_half p

lemma support_uStated (ε ε' : ℤˣ) :
    (uStated ε ε').support = sharedPoints ∪
      columnPiece (id ∘ halfPlanePoint) (1 / 2) (1 / 2) (strandsModel ∩ halfBox) := by
  rw [support_single _ rfl uBand rfl fun _ => rfl, sharedPoints, columnPiece_half, image_uBand]

lemma support_turnStated :
    turnStated.support = sharedPoints ∪
      columnPiece (id ∘ halfPlanePoint) (1 / 2) (1 / 2) (turnbackModel ∩ halfBox) := by
  have hs : turnStated.support = range turnBand := by
    ext q
    simp only [Tangle.support, mem_union, mem_iUnion]
    constructor
    · rintro (⟨i, hi⟩ | ⟨i, -⟩)
      exacts [hi, i.elim0]
    · exact fun hq => .inl ⟨⟨0, Nat.one_pos⟩, hq⟩
  rw [hs, sharedPoints, columnPiece_half, range_turnBand]

lemma ends_uStated (ε ε' : ℤˣ) :
    (uStated ε ε').statedEnds = columnEnds (id ∘ halfPlanePoint) (1 / 2) (1 / 2)
      {(strandHighEnd, ε), (strandLowEnd, ε')} := by
  have hv : ∀ b : Bool, ((uStated ε ε').endPoint ((⟨0, Nat.one_pos⟩ : Fin 1), b)).proj =
      column (id ∘ halfPlanePoint) (1 / 2) (1 / 2) (cond b strandHighEnd strandLowEnd) :=
      fun b => by
    have hb := congrArg Bundle.TotalSpace.proj (column_half (cond b strandHighEnd strandLowEnd))
    refine Eq.trans ?_ hb.symm
    cases b <;>
      simp [Tangle.endPoint, uStated, uBand, endTime, arcAngle_zero, arcAngle_one, arcX_start,
        arcX_end, turnY_start, turnY_end, strandHighEnd, strandLowEnd, verticalPoint] <;> norm_num
  ext q
  simp only [columnEnds, image_pair]
  constructor
  · rintro ⟨⟨i, b⟩, rfl⟩
    obtain rfl : i = (⟨0, Nat.one_pos⟩ : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    cases b
    exacts [.inr (Prod.ext (hv false) rfl), .inl (Prod.ext (hv true) rfl)]
  · rintro (rfl | rfl)
    exacts [⟨((⟨0, Nat.one_pos⟩ : Fin 1), true), Prod.ext (hv true) rfl⟩,
      ⟨((⟨0, Nat.one_pos⟩ : Fin 1), false), Prod.ext (hv false) rfl⟩]

lemma isBoundaryTriple_uStated :
    IsBoundaryTriple (ManifoldOrientation.halfSpace 2) (uStated (-1) 1) (uStated 1 (-1))
      turnStated := by
  refine ⟨id, 1 / 2, 1 / 2, sharedPoints, ∅, isPositiveHalfPlaneChart_id,
    ⟨by norm_num, by norm_num, by norm_num, ?_⟩, ?_, ⟨support_uStated _ _, ?_⟩,
    ⟨support_uStated _ _, ?_⟩, ⟨support_turnStated, ?_⟩⟩
  · refine Set.disjoint_left.2 ?_
    rintro _ ⟨_, ⟨q, ⟨-, hq⟩, rfl⟩, rfl⟩ ⟨p, ⟨hp0, hp⟩, e⟩
    have h := (halfPlanePoint_inj hp0 (zero_le_one.trans hq) (congrArg Prod.fst e)).1
    exact (not_lt.2 (h ▸ hq : 1 ≤ p 0)) (abs_lt.1 (hp 0)).2
  · rintro _ ⟨q, ⟨-, hq⟩, rfl⟩ hx
    have hm : halfPlanePoint q ∈ (𝓡∂ 2).boundary (EuclideanHalfSpace 2) :=
      connectedComponentIn_subset _ _ hx
    have hb : (halfPlanePoint q).1 0 = 0 := (isBoundaryPoint_halfPlane _).1 hm
    rw [val_halfPlanePoint (zero_le_one.trans hq)] at hb
    simp at hb
    rw [mem_ofPred_eq, hb] at hq
    norm_num at hq
  · rw [ends_uStated, empty_union]
  · rw [ends_uStated, empty_union]
  · rw [show turnStated.statedEnds = ∅ from eq_empty_of_forall_notMem fun _ ⟨p, _⟩ => p.1.elim0]
    simp [columnEnds]

end Canon.Skein

end
