import Canon.Skein.Stated.RepresentationVariety
import Mathlib.Geometry.Manifold.Instances.Real

noncomputable section

open Set unitInterval
open scoped Manifold

namespace QT.Witnesses.Skein.Stated.RepresentationVariety

/-- The model of the square `I × I`, a surface with corners. -/
abbrev squareModel : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1))
    (ModelProd (EuclideanHalfSpace 1) (EuclideanHalfSpace 1)) :=
  (𝓡∂ 1).prod (𝓡∂ 1)

/-- The edges of the bigon: the bottom side `t ↦ (t, 0)` and the top side `t ↦ (1 - t, 1)`. -/
def bigonEdge (b : Bool) : C(I, I × I) :=
  cond b ⟨fun t => (σ t, 1), by fun_prop⟩ ⟨fun t => (t, 0), by fun_prop⟩

theorem zero_mem_boundary : (0 : I) ∈ (𝓡∂ 1).boundary I := by
  rw [boundary_Icc]
  exact Or.inl rfl

theorem one_mem_boundary : (1 : I) ∈ (𝓡∂ 1).boundary I := by
  rw [boundary_Icc]
  exact Or.inr rfl

/-- The bigon `B`: the square `I × I` with its bottom and top sides as the two boundary edges. -/
def bigon : ArcMarkedSurface squareModel (I × I) where
  Edge := Bool
  edge := bigonEdge
  injective := by
    rintro ⟨a, s⟩ ⟨b, t⟩ h
    cases a <;> cases b <;> simp [bigonEdge] at h ⊢
    all_goals exact h
  edge_mem a t := by
    rw [ModelWithCorners.boundary_prod]
    refine Or.inl ⟨trivial, ?_⟩
    cases a
    · exact zero_mem_boundary
    · exact one_mem_boundary
  finrank_eq := by simp
  compactSpace := inferInstance
  t2Space := inferInstance

/-- `1/2 ∈ I`. -/
def half : I := ⟨1 / 2, by norm_num, by norm_num⟩

theorem basepoint_false : bigon.basepoint false = (half, 0) := by
  ext <;> simp [ArcMarkedSurface.basepoint, bigon, bigonEdge, half]

theorem basepoint_true : bigon.basepoint true = (half, 1) := by
  ext <;> simp [ArcMarkedSurface.basepoint, bigon, bigonEdge, half, coe_symm_eq]
  norm_num

/-- The vertical segment `t ↦ (1/2, t)` from `v_false = (1/2, 0)` to `v_true = (1/2, 1)`. -/
def verticalPath : Path (bigon.basepoint false) (bigon.basepoint true) where
  toFun t := (half, t)
  continuous_toFun := by fun_prop
  source' := basepoint_false.symm
  target' := basepoint_true.symm

theorem range_verticalPath : range verticalPath = {p : I × I | p.1 = half} := by
  ext ⟨x, y⟩
  constructor
  · rintro ⟨t, ht⟩
    exact (congrArg Prod.fst ht).symm
  · rintro (rfl : x = half)
    exact ⟨y, rfl⟩

/-- The retraction `(x, y) ↦ (1/2, y)` of the bigon onto the segment. -/
def retraction : C(I × I, I × I) := ⟨fun p => (half, p.2), by fun_prop⟩

/-- `(s, (x, y)) ↦ ((1 - s) x + s/2, y)`: the straight-line deformation of `id` into the
retraction, fixing the vertical line `x = 1/2` pointwise. -/
def retractionHomotopy :
    (ContinuousMap.id (I × I)).HomotopyRel retraction {p | p.1 = half} where
  toFun q := (⟨(1 - (q.1 : ℝ)) * q.2.1 + q.1 * (1 / 2), by
      constructor <;> nlinarith [q.1.2.1, q.1.2.2, q.2.1.2.1, q.2.1.2.2]⟩, q.2.2)
  continuous_toFun := by fun_prop
  map_zero_left p := by ext <;> simp
  map_one_left p := by ext <;> simp [retraction, half]
  prop' t p hp := by
    change p.1 = half at hp
    ext
    · simp [hp, half]
      ring
    · rfl

/-- The segment graph of the bigon: vertices `V = {v_false, v_true}`, one oriented edge
`v_false → v_true`, the vertical segment; the bigon deformation retracts onto it (the source's
`|E(Γ)| = 2g - 1 + |A| + n = -1 + 2 + 0 = 1` for `g = n = 0`, `|A| = 2`).
See more: karuo-korinman-semi-weight, Definition 3.1(3).
Catalogue: qt-def-presenting-graph-of-a-marked-surface. -/
def segment : bigon.PresentingGraph where
  Arrow := Unit
  src _ := false
  tgt _ := true
  path _ := verticalPath
  embedded e e' s t h := by
    left
    refine ⟨Subsingleton.elim e e', ?_⟩
    exact congrArg Prod.snd h
  avoids e s a h := by
    cases a
    · exact Or.inl (congrArg Prod.snd (h.trans basepoint_false))
    · exact Or.inr (congrArg Prod.snd (h.trans basepoint_true))
  retract := by
    have hA : range bigon.basepoint ∪ ⋃ _ : Unit, range verticalPath = {p | p.1 = half} := by
      rw [iUnion_const, range_verticalPath]
      refine union_eq_right.2 ?_
      rintro _ ⟨a, rfl⟩
      cases a
      · rw [basepoint_false]; rfl
      · rw [basepoint_true]; rfl
    refine ⟨retraction, fun x => ?_, ?_⟩
    · rw [hA]
      rfl
    · rw [hA]
      exact ⟨retractionHomotopy⟩

end QT.Witnesses.Skein.Stated.RepresentationVariety
