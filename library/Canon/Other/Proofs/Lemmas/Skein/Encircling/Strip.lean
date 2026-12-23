import Canon.Other.Proofs.Lemmas.Skein.Encircling.GraphPath
import Canon.Other.Proofs.Lemmas.Skein.Homotopy.PositiveEmbedding
import Canon.Other.Proofs.Lemmas.Skein.LineKink.Turn

/-!
# Strips of a box

A strip of a box along a straight strand is again a box. A link that holds vertically framed
points in the box holds their pullback in the strip, and points inside the strip may be exchanged
there for others.
-/

noncomputable section

open Set Function Bundle
open scoped Manifold ContDiff

namespace Canon.Skein.Encircling

open LineKink (Space framed axis)

/-- The linear map that scales the first coordinate by `w`. -/
def stripLinear (w : ℝ) (hw : w ≠ 0) : Space ≃L[ℝ] Space :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun p => !₂[w * p 0, p 1, p 2]
      invFun := fun p => !₂[p 0 / w, p 1, p 2]
      map_add' := fun p q => by ext i; fin_cases i <;> simp [mul_add]
      map_smul' := fun r p => by ext i; fin_cases i <;> simp; ring
      left_inv := fun p => by ext i; fin_cases i <;> simp [hw]
      right_inv := fun p => by ext i; fin_cases i <;> simp; field_simp }

/-- The strip of half width `w` round the strand at the position `m`, as a box. -/
def stripChart (m w : ℝ) (p : Space) : Space := !₂[m + w * p 0, p 1, p 2]

variable {m w : ℝ}

lemma stripChart_eq (hw : w ≠ 0) :
    stripChart m w = fun p => graphPt (m, 0) 0 + stripLinear w hw p :=
  funext fun p => by ext i; fin_cases i <;> simp [stripChart, stripLinear, graphPt]

lemma det_stripLinear_pos (hw : 0 < w) :
    0 < (Matrix.of fun i j : Fin 3 =>
      (stripLinear w hw.ne' (EuclideanSpace.single j (1 : ℝ))) i).det := by
  rw [Matrix.det_fin_three]
  simp [stripLinear, hw]

lemma isPositiveEmbedding_stripChart (hw : 0 < w) :
    IsPositiveEmbedding (standardOrientation 3) (stripChart m w) := by
  rw [stripChart_eq hw.ne']
  exact ⟨((stripLinear w hw.ne').toHomeomorph.trans
      (Homeomorph.addLeft (graphPt (m, 0) 0))).isOpenEmbedding,
    (contDiff_const.add (stripLinear w hw.ne').contDiff).contMDiff, finrank_euclideanSpace_fin,
    Closure.isPositiveFrame_affine _ _ (det_stripLinear_pos hw) _⟩

lemma differential_stripChart_vertical (hw : 0 < w) (p : Space) :
    differential (𝓡 3) (𝓡 3) (stripChart m w) p vertical = vertical := by
  rw [Closure.differential_eq_fderiv, stripChart_eq hw.ne', fderiv_const_add,
    ContinuousLinearEquiv.fderiv]
  ext i
  fin_cases i <;> simp [stripLinear, vertical]

lemma stripChart_mem_modelBox (hm : |m| + w < 1) (hw : 0 < w) {p : Space} (hp : p ∈ modelBox) :
    stripChart m w p ∈ modelBox := by
  intro i
  fin_cases i
  · show |m + w * p 0| < 1
    refine (abs_add_le _ _).trans_lt (lt_of_le_of_lt ?_ hm)
    rw [abs_mul, abs_of_pos hw]
    nlinarith [hp 0]
  exacts [hp 1, hp 2]

/-- The framed points of space that the strip carries to those of a set. -/
def stripSet (m w : ℝ) (Q : Set (Space × Space)) : Set (Space × Space) :=
  {q | (stripChart m w q.1, q.2) ∈ Q}

lemma stripSet_union (Q Q' : Set (Space × Space)) :
    stripSet m w (Q ∪ Q') = stripSet m w Q ∪ stripSet m w Q' := rfl

lemma stripSet_graphSet (hw : w ≠ 0) (f : ℝ → ℝ × ℝ) :
    stripSet m w (graphSet f) = graphSet fun y => (((f y).1 - m) / w, (f y).2) := by
  ext q
  simp [stripSet, graphSet, stripChart, eq_div_iff hw, eq_sub_iff_add_eq, add_comm,
    mul_comm w]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {φ : Space → M}
  {C : Set (TangentBundle I M)} {P Q : Set (Space × Space)} {L : FramedLink I M}

variable (I) in
/-- The framed points outside a strip, together with those outside the box. -/
def stripOutside (φ : Space → M) (C : Set (TangentBundle I M)) (m w : ℝ)
    (Q : Set (Space × Space)) : Set (TangentBundle I M) :=
  C ∪ framed I φ '' {q ∈ inBox Q | q.1 ∉ stripChart m w '' modelBox}

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
lemma image_framed_strip (hφ : ContMDiff (𝓡 3) I ∞ φ) (hm : |m| + w < 1) (hw : 0 < w)
    (hQ : ∀ q ∈ Q, q.2 = vertical) :
    framed I (φ ∘ stripChart m w) '' inBox (stripSet m w Q) =
      framed I φ '' {q ∈ inBox Q | q.1 ∈ stripChart m w '' modelBox} := by
  have key : ∀ p, framed I (φ ∘ stripChart m w) (p, vertical) =
      framed I φ (stripChart m w p, vertical) := fun p => by
    rw [framed, tangentMap_comp_at _ (hφ.mdifferentiableAt (by simp))
      ((isPositiveEmbedding_stripChart hw).2.1.mdifferentiableAt (by simp))]
    exact congrArg (tangentMap (𝓡 3) I φ)
      (TotalSpace.ext rfl (heq_of_eq (differential_stripChart_vertical hw p)))
  ext z
  constructor
  · rintro ⟨⟨p, v⟩, ⟨hq, hp⟩, rfl⟩
    obtain rfl : v = vertical := hQ _ hq
    exact ⟨_, ⟨⟨hq, stripChart_mem_modelBox hm hw hp⟩, p, hp, rfl⟩, (key p).symm⟩
  · rintro ⟨⟨x, v⟩, ⟨⟨hq, -⟩, p, hp, hpx⟩, rfl⟩
    obtain rfl : v = vertical := hQ _ hq
    obtain rfl : stripChart m w p = x := hpx
    exact ⟨(p, vertical), ⟨hq, hp⟩, key p⟩

variable {o : ManifoldOrientation I M}

/-- A link holds vertically framed points in a box, those of `P` all in the strip, exactly when it
holds their pullback in the strip. -/
lemma holdsInBox_strip_iff (hφ : IsPositiveEmbedding o φ) (hm : |m| + w < 1) (hw : 0 < w)
    (hC : Disjoint (TotalSpace.proj '' C) (φ '' modelBox))
    (hP : ∀ q ∈ P, q.2 = vertical) (hQ : ∀ q ∈ Q, q.2 = vertical)
    (hPU : ∀ q ∈ inBox P, q.1 ∈ stripChart m w '' modelBox) :
    HoldsInBox (φ ∘ stripChart m w) (stripOutside I φ C m w Q) (stripSet m w (P ∪ Q)) L ↔
      HoldsInBox φ C (P ∪ Q) L := by
  have hsub : stripChart m w '' modelBox ⊆ modelBox :=
    image_subset_iff.2 fun p hp => stripChart_mem_modelBox hm hw hp
  have hd : Disjoint (TotalSpace.proj '' stripOutside I φ C m w Q)
      ((φ ∘ stripChart m w) '' modelBox) := by
    rw [stripOutside, image_union, disjoint_union_left, image_comp]
    refine ⟨hC.mono_right (image_mono hsub), Set.disjoint_left.2 ?_⟩
    rintro _ ⟨_, ⟨q, hq, rfl⟩, rfl⟩ ⟨x, hx, e⟩
    exact hq.2 ((hφ.1.injective e : x = q.1) ▸ hx)
  have hsplit : stripOutside I φ C m w Q ∪
      framed I (φ ∘ stripChart m w) '' inBox (stripSet m w (P ∪ Q)) =
      C ∪ framed I φ '' inBox (P ∪ Q) := by
    rw [image_framed_strip hφ.2.1 hm hw fun q hq => hq.elim (hP q) (hQ q), stripOutside,
      union_assoc, ← image_union]
    congr 2
    ext q
    constructor
    · rintro (⟨⟨h, hb⟩, -⟩ | ⟨h, -⟩)
      exacts [⟨.inr h, hb⟩, h]
    · rintro h
      by_cases hU : q.1 ∈ stripChart m w '' modelBox
      · exact .inr ⟨h, hU⟩
      · exact .inl ⟨⟨h.1.resolve_left fun hqP => hU (hPU q ⟨hqP, h.2⟩), h.2⟩, hU⟩
  exact ⟨fun h => ⟨hC, h.2.trans hsplit⟩, fun h => ⟨hd, h.2.trans hsplit.symm⟩⟩

end Canon.Skein.Encircling
