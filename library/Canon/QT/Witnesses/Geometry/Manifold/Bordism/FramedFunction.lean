import Canon.Geometry.Manifold.Bordism.FramedFunction
import Canon.Geometry.Manifold.Bordism.FramedFunction.Sanity

open Set Topology Manifold Bordism FramedFunctionBordismSanity
open scoped Manifold ContDiff

noncomputable section

namespace QT.Witnesses.Geometry.Manifold.Bordism.FramedFunction

/-- The closed `0`-manifold `M = pt ⊔ pt = ℝ⁰ ⊕ ℝ⁰` (Mathlib's `ChartedSpace.sum` and
`IsManifold.disjointUnion`). -/
abbrev TwoPts : Type := EuclideanSpace ℝ (Fin 0) ⊕ EuclideanSpace ℝ (Fin 0)

instance : CompactSpace (EuclideanSpace ℝ (Fin 0)) := Finite.compactSpace

/-- `pt ⊔ pt` has two points. -/
theorem natCard_twoPts : Nat.card TwoPts = 2 := by
  rw [Nat.card_sum, Nat.card_unique (α := EuclideanSpace ℝ (Fin 0))]

/-- The identification `pt ⊔ pt ≃ ∂[0, 1]`: the first point to `0`, the second to `1`. -/
def ends : TwoPts → Icc (0 : ℝ) 1 :=
  Sum.elim (fun _ => ⊥) (fun _ => ⊤)

theorem continuous_ends : Continuous ends := by
  unfold ends
  exact continuous_const.sumElim continuous_const

theorem ends_injective : Function.Injective ends := by
  rintro (p | p) (q | q) h
  · exact congrArg Sum.inl (Subsingleton.elim p q)
  · have := congrArg Subtype.val h
    norm_num [ends] at this
  · have := congrArg Subtype.val h
    norm_num [ends] at this
  · exact congrArg Sum.inr (Subsingleton.elim p q)

/-- The two ends are exactly the boundary of `[0, 1]`. -/
theorem range_ends : range ends = (𝓡∂ 1).boundary (Icc (0 : ℝ) 1) := by
  unfold ends
  rw [Sum.elim_range, range_const, range_const, boundary_Icc, singleton_union]

/-- `pt ⊔ pt → [0, 1]` is a smooth embedding onto the boundary. -/
theorem isSmoothEmbedding_ends : IsSmoothEmbedding (𝓡 0) (𝓡∂ 1) ∞ ends :=
  isSmoothEmbedding_toIcc ends continuous_ends ends_injective <| by
    rintro (p | p)
    · exact extend_chartAt_bot
    · exact extend_chartAt_top

/-- The interval `[0, 1]` as an object of `B(pt ⊔ pt)` (`n = 2`): a compact `1`-manifold with
boundary with the diffeomorphism `∂[0, 1] = {0, 1} ≃ pt ⊔ pt` (Lurie, §3.4 (i), p. 70). The
`𝓡 0 = ℝ⁰` in its type is the model of the `0`-manifold `M = pt ⊔ pt` (dimension `n − 2 = 0`),
not a degenerate parameter: `M` has two points (`natCard_twoPts`). -/
def intervalBounded : BoundedManifold (𝓡 0) TwoPts (𝓡∂ 1) where
  carrier := Icc (0 : ℝ) 1
  boundaryMap := ends
  isSmoothEmbedding := isSmoothEmbedding_ends
  range_boundaryMap := range_ends

theorem intervalBounded_carrier : intervalBounded.carrier = Icc (0 : ℝ) 1 := rfl

/-- The first point goes to the left end `0`. -/
theorem intervalBounded_boundaryMap_inl (x : EuclideanSpace ℝ (Fin 0)) :
    intervalBounded.boundaryMap (Sum.inl x) = (⊥ : Icc (0 : ℝ) 1) := rfl

/-- The second point goes to the right end `1`. -/
theorem intervalBounded_boundaryMap_inr (x : EuclideanSpace ℝ (Fin 0)) :
    intervalBounded.boundaryMap (Sum.inr x) = (⊤ : Icc (0 : ℝ) 1) := rfl

/-- The boundary of the object is `M` (`∂X ≃ M`, with `M` of cardinality two): the
boundary points of `[0, 1]` are in bijection with `pt ⊔ pt`. -/
theorem natCard_boundary_intervalBounded :
    Nat.card ((𝓡∂ 1).boundary intervalBounded.carrier) = 2 := by
  rw [← intervalBounded.range_boundaryMap,
    Nat.card_range_of_injective (f := intervalBounded.boundaryMap) ends_injective, natCard_twoPts]

/-- At an end point `c` of `[0, 1]` (its extended chart sends it to `0`), the slice
`x ↦ (x, c)` is a smooth embedding `[0, 1] → [0, 1]²`: in product charts it is `u ↦ (u, 0)`. -/
theorem isSmoothEmbedding_slice (c : Icc (0 : ℝ) 1)
    (hc : (chartAt (EuclideanHalfSpace 1) c).extend (𝓡∂ 1) c = 0) :
    IsSmoothEmbedding (𝓡∂ 1) ((𝓡∂ 1).prod (𝓡∂ 1)) ∞ (fun x : Icc (0 : ℝ) 1 => (x, c)) :=
  ⟨IsImmersionOfComplement.isImmersion (F := EuclideanSpace ℝ (Fin 1)) fun x =>
    IsImmersionAtOfComplement.mk_of_continuousAt (by fun_prop) (ContinuousLinearEquiv.refl ℝ _)
      (chartAt _ x) ((chartAt _ x).prod (chartAt _ c)) (mem_chart_source _ _)
      ⟨mem_chart_source _ _, mem_chart_source _ _⟩
      (IsManifold.chart_mem_maximalAtlas _) (IsManifold.chart_mem_maximalAtlas (x, c))
      fun u hu => by
        rw [Function.comp_apply, Function.comp_apply, OpenPartialHomeomorph.extend_prod,
          PartialEquiv.prod_coe]
        dsimp only
        rw [((chartAt _ x).extend (𝓡∂ 1)).right_inv hu, hc]
        rfl,
    ((continuous_id.prodMk continuous_const).isClosedEmbedding
      fun a b h => (Prod.ext_iff.1 h).1).isEmbedding⟩

/-- The square `[0, 1]² : [0, 1] → [0, 1]`, a 1-morphism of `B(pt ⊔ pt)` (`n = 2`, Lurie, §3.4
(ii), p. 70): the compact manifold with corners `[0, 1] × [0, 1]` on `(𝓡∂ 1).prod (𝓡∂ 1)`, in
along the bottom edge `[0, 1] × {0}`, out along the top edge `[0, 1] × {1}`, and trivial along
`M = pt ⊔ pt`: the collar `(pt ⊔ pt) × [0, 1] ≃ {0, 1} × [0, 1]` is the two vertical edges, so
`∂B = X ∪ (M × [0, 1]) ∪ X'`. -/
def squareRel : RelBordism ((𝓡∂ 1).prod (𝓡∂ 1)) intervalBounded intervalBounded where
  carrier := Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1
  incoming := fun x => (x, ⊥)
  outgoing := fun x => (x, ⊤)
  collar := Prod.map ends id
  isSmoothEmbedding_incoming := isSmoothEmbedding_slice ⊥ extend_chartAt_bot
  isSmoothEmbedding_outgoing := isSmoothEmbedding_slice ⊤ extend_chartAt_top
  isSmoothEmbedding_collar := isSmoothEmbedding_ends.prodMap IsSmoothEmbedding.id
  disjoint_range := by
    rw [Set.disjoint_left]
    rintro _ ⟨x, rfl⟩ ⟨y, h⟩
    have := congrArg (fun p : Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1 => (p.2 : ℝ)) h
    norm_num at this
  collar_zero := fun _ => rfl
  collar_one := fun _ => rfl
  boundary_eq := by
    rw [ModelWithCorners.boundary_prod, range_prodMap, range_ends, range_id, boundary_Icc]
    ext ⟨a, b⟩
    change (a ∈ univ ∧ b ∈ ({⊥, ⊤} : Set _)) ∨ (a ∈ ({⊥, ⊤} : Set _) ∧ b ∈ univ) ↔ _
    simp only [mem_union, Set.mem_prod, mem_univ, mem_insert_iff, mem_singleton_iff, mem_range,
      true_and, and_true]
    constructor
    · rintro ((rfl | rfl) | (rfl | rfl))
      · exact Or.inl (Or.inl ⟨a, rfl⟩)
      · exact Or.inr ⟨a, rfl⟩
      · exact Or.inl (Or.inr (Or.inl rfl))
      · exact Or.inl (Or.inr (Or.inr rfl))
    · rintro ((⟨y, h⟩ | h | h) | ⟨y, h⟩)
      · exact Or.inl (Or.inl (congrArg Prod.snd h).symm)
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
      · exact Or.inl (Or.inr (congrArg Prod.snd h).symm)

/-- The incoming boundary is the bottom edge. -/
theorem squareRel_incoming (x : Icc (0 : ℝ) 1) : squareRel.incoming x = (x, ⊥) := rfl

/-- The outgoing boundary is the top edge. -/
theorem squareRel_outgoing (x : Icc (0 : ℝ) 1) : squareRel.outgoing x = (x, ⊤) := rfl

/-- The collar sends the first point of `M` to the left edge, the second to the right. -/
theorem squareRel_collar (x y : EuclideanSpace ℝ (Fin 0)) (t : unitInterval) :
    squareRel.collar (Sum.inl x, t) = (⊥, t) ∧ squareRel.collar (Sum.inr y, t) = (⊤, t) :=
  ⟨rfl, rfl⟩

end QT.Witnesses.Geometry.Manifold.Bordism.FramedFunction

