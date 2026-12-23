import Canon.Skein.Stated.Groupoid
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Geometry.Manifold.Instances.Real

noncomputable section

open Set unitInterval CategoryTheory
open scoped Manifold

namespace QT.Witnesses.Skein.Stated.Groupoid

/-- The model of the square `I × I`, a surface with corners. -/
abbrev squareModel : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1))
    (ModelProd (EuclideanHalfSpace 1) (EuclideanHalfSpace 1)) :=
  (𝓡∂ 1).prod (𝓡∂ 1)

/-- `y ↦ y / 3`. -/
def third : C(I, I) :=
  ⟨fun y => ⟨y / 3, by have := nonneg y; positivity, by have := le_one y; linarith⟩,
    (continuous_subtype_val.div_const 3).subtype_mk _⟩

/-- `s ↦ (1 + s) / 3`. -/
def middleThird : C(I, I) :=
  ⟨fun s => ⟨(1 + s) / 3, by have := nonneg s; positivity, by have := le_one s; linarith⟩,
    ((continuous_const.add continuous_subtype_val).div_const 3).subtype_mk _⟩

/-- The edges of the bigon: the bottom side `t ↦ (t, 0)` and the top side `t ↦ (1 - t, 1)`. -/
def bigonEdge (b : Bool) : C(I, I × I) :=
  cond b ⟨fun t => (σ t, 1), by fun_prop⟩ ⟨fun t => (t, 0), by fun_prop⟩

@[simp] theorem coe_third (y : I) : (third y : ℝ) = y / 3 := rfl

@[simp] theorem coe_middleThird (s : I) : (middleThird s : ℝ) = (1 + s) / 3 := rfl

theorem zero_mem_boundary : (0 : I) ∈ (𝓡∂ 1).boundary I := by
  rw [boundary_Icc]
  exact Or.inl rfl

theorem one_mem_boundary : (1 : I) ∈ (𝓡∂ 1).boundary I := by
  rw [boundary_Icc]
  exact Or.inr rfl

/-- The bigon `B = (D², {a_false, a_true})`, realised as the square `I × I` with its bottom and
top sides as the two boundary edges. -/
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

/-- The vertical segment `t ↦ (1/2, t)` from `v_{a_false} = (1/2, 0)` to `v_{a_true} = (1/2, 1)`. -/
def verticalPath : Path (bigon.basepoint false) (bigon.basepoint true) where
  toFun t := (⟨1 / 2, by norm_num, by norm_num⟩, t)
  continuous_toFun := by fun_prop
  source' := by
    ext <;> simp [ArcMarkedSurface.basepoint, bigon, bigonEdge]
  target' := by
    ext <;> simp [ArcMarkedSurface.basepoint, bigon, bigonEdge, coe_symm_eq]
    all_goals norm_num

/-- A set of generators of `Π₁(B, V)` for the bigon: the single path `β : v_{a_false} → v_{a_true}`
crossing the bigon from one edge to the other (the generator of `P(Γ, c)`, `Γ` the segment).
See more: korinman-stated-skein-survey, Definition 2.28(1), Example 2.29(2).
Catalogue: qt-def-set-of-generators-for-the-fundamental-groupoid-1-v. -/
def bigonGenerators : bigon.GroupoidGenerators where
  ι := Unit
  src _ := false
  tgt _ := true
  path _ := verticalPath
  eq_top P hP h := by
    have : ContractibleSpace I := Convex.contractibleSpace (convex_Icc (0 : ℝ) 1) ⟨0, by simp⟩
    have key : ∀ X Y : bigon.FundamentalGroupoid, ∃ g : X ⟶ Y, g ∈ P.arrows X Y := by
      intro X Y
      cases X <;> cases Y
      exacts [⟨_, hP.wide _⟩, ⟨_, h ()⟩, ⟨_, P.inv (h ())⟩, ⟨_, hP.wide _⟩]
    refine Subgroupoid.ext (funext fun X => funext fun Y => Set.eq_univ_of_forall fun f => ?_)
    obtain ⟨g, hg⟩ := key X Y
    have e : f = g := by
      ext
      exact Subsingleton.elim (α := Path.Homotopic.Quotient _ _) _ _
    rw [e]
    exact hg

/-- `β` generates `Π₁(B, V)`: the bigon is contractible, so each hom-set of `Π₁(B, V)` is a point,
and the free groupoid on `β` connects `a_false` and `a_true`. -/
theorem bigonGenerators_isGenerating : bigonGenerators.IsGenerating := by
  have : ContractibleSpace I := Convex.contractibleSpace (convex_Icc (0 : ℝ) 1) ⟨0, by simp⟩
  refine ⟨fun {X Y} f => ?_⟩
  have key : Nonempty (X ⟶ Y) := by
    obtain ⟨a⟩ := X
    obtain ⟨b⟩ := Y
    have m := (@Quiver.FreeGroupoid.of _ (ArcMarkedSurface.instQuiverVertex bigonGenerators)).map
      (X := false) (Y := true) ⟨(), rfl, rfl⟩
    cases a <;> cases b
    exacts [⟨𝟙 _⟩, ⟨m⟩, ⟨Groupoid.inv m⟩, ⟨𝟙 _⟩]
  obtain ⟨g⟩ := key
  refine ⟨g, ?_⟩
  ext
  exact Subsingleton.elim (α := Path.Homotopic.Quotient _ _) _ _

/-- The segment graph `Γ`: two vertices `false → true`, one edge, one half-edge at each vertex.
See more: korinman-stated-skein-survey, Example 2.29(2).
Catalogue: qt-con-ribbon-graph-fat-graph-surface. -/
def segmentGraph : OrientedCiliatedGraph where
  V := Bool
  E := Unit
  src _ := false
  tgt _ := true
  rank _ := 0
  rank_injOn v := by
    rintro ⟨⟨⟩, b⟩ hb ⟨⟨⟩, b'⟩ hb' -
    cases b <;> cases b' <;> simp_all

/-- The discs of the bigon: `D_false = I × [0, 1/3]` and `D_true = I × [2/3, 1]` upside down. -/
def bigonRect (v : Bool) : C(I × I, I × I) :=
  cond v ⟨fun p => (σ p.1, σ (third p.2)), by fun_prop⟩ ⟨fun p => (p.1, third p.2), by fun_prop⟩

/-- The band of the bigon: `B_e = I × [1/3, 2/3]`, its core `s ↦ (1/2, (1 + s) / 3)`. -/
def bigonBand (_e : Unit) : C(I × I, I × I) :=
  ⟨fun p => (p.2, middleThird p.1), by fun_prop⟩

/-- The attaching maps: the identity at the source end, `σ` at the (upside down) target end. -/
def bigonAttach (h : Unit × Bool) : C(I, I) :=
  cond h.2 ⟨σ, continuous_symm⟩ (ContinuousMap.id I)

/-- The bigon is `Σ(Γ)` for the segment graph `Γ`: two discs joined by one untwisted band.
See more: korinman-stated-skein-survey, Example 2.29(2).
Catalogue: qt-con-ribbon-graph-fat-graph-surface. -/
def bigonFatGraph : segmentGraph.FatGraphStructure bigon where
  vertexEdge := Equiv.refl Bool
  rect := bigonRect
  band := bigonBand
  attach := bigonAttach
  isEmbedding := by
    refine ⟨fun v => ?_, fun e => ?_⟩
    · refine ((bigonRect v).continuous.isClosedEmbedding fun p q h => ?_).isEmbedding
      cases v <;> simp [bigonRect, Prod.ext_iff, Subtype.ext_iff, coe_symm_eq] at h <;>
        ext <;> linarith [h.1, h.2]
    · refine ((bigonBand e).continuous.isClosedEmbedding fun p q h => ?_).isEmbedding
      simp [bigonBand, Prod.ext_iff, Subtype.ext_iff] at h
      ext <;> linarith [h.1, h.2]
  cover := by
    refine eq_univ_of_forall fun ⟨x, y⟩ => ?_
    by_cases h1 : (y : ℝ) ≤ 1 / 3
    · refine Or.inl (mem_iUnion.2 ⟨false, ⟨(x, ⟨3 * y, by linarith [nonneg y], by linarith⟩), ?_⟩⟩)
      ext <;> simp [bigonRect]
    by_cases h2 : 2 / 3 ≤ (y : ℝ)
    · refine Or.inl (mem_iUnion.2 ⟨true,
        ⟨(σ x, ⟨3 * (1 - y), by linarith [le_one y], by linarith⟩), ?_⟩⟩)
      ext <;> simp [bigonRect, coe_symm_eq]
    · refine Or.inr (mem_iUnion.2 ⟨(),
        ⟨(⟨3 * y - 1, by linarith, by linarith⟩, x), ?_⟩⟩)
      ext <;> simp [bigonBand]
  edge_eq v t := by
    change bigonEdge v t = bigonRect v (t, 0)
    cases v <;> ext <;> simp [bigonEdge, bigonRect, coe_symm_eq]
  disjoint := by
    refine ⟨fun v w hvw => ?_, fun e e' h => (h rfl).elim⟩
    cases v <;> cases w
    · exact (hvw rfl).elim
    · refine Set.disjoint_left.2 ?_
      rintro _ ⟨p, rfl⟩ ⟨q, hq⟩
      have := congrArg (fun z : I × I => (z.2 : ℝ)) hq
      simp [bigonRect, coe_symm_eq] at this
      linarith [le_one p.2, le_one q.2]
    · refine Set.disjoint_left.2 ?_
      rintro _ ⟨p, rfl⟩ ⟨q, hq⟩
      have := congrArg (fun z : I × I => (z.2 : ℝ)) hq
      simp [bigonRect, coe_symm_eq] at this
      linarith [le_one p.2, le_one q.2]
    · exact (hvw rfl).elim
  mem_rect e v p := by
    have h0 := nonneg p.1
    have h1 := le_one p.1
    cases v
    · constructor
      · rintro ⟨q, hq⟩
        have := congrArg (fun z : I × I => (z.2 : ℝ)) hq
        simp [bigonRect, bigonBand] at this
        exact ⟨false, Subtype.ext (show (p.1 : ℝ) = 0 by linarith [le_one q.2]), rfl⟩
      · rintro ⟨b, hb, hv⟩
        cases b
        · refine ⟨(p.2, 1), ?_⟩
          ext <;> simp [bigonRect, bigonBand, hb]
        · exact absurd hv (by simp [OrientedCiliatedGraph.endpoint, segmentGraph])
    · constructor
      · rintro ⟨q, hq⟩
        have := congrArg (fun z : I × I => (z.2 : ℝ)) hq
        simp [bigonRect, bigonBand, coe_symm_eq] at this
        exact ⟨true, Subtype.ext (show (p.1 : ℝ) = 1 by linarith [le_one q.2]), rfl⟩
      · rintro ⟨b, hb, hv⟩
        cases b
        · exact absurd hv (by simp [OrientedCiliatedGraph.endpoint, segmentGraph])
        · refine ⟨(σ p.2, 1), ?_⟩
          ext <;> simp [bigonRect, bigonBand, hb, coe_symm_eq]
          all_goals norm_num
  band_end e b u := by
    cases b <;> ext <;> simp [bigonBand, bigonRect, bigonAttach, OrientedCiliatedGraph.endpoint,
      segmentGraph, coe_symm_eq]
    all_goals norm_num
  attach_mono e := ⟨strictMono_id, strictAnti_symm⟩
  attach_lt _ _ _ h := absurd h (lt_irrefl 0)

end QT.Witnesses.Skein.Stated.Groupoid
