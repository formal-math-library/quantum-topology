import Canon.Lemmas.Manifold3.BoundingSurface
import Canon.Topology.ThreeManifold.ThurstonNorm.NormMinimizing

universe u

noncomputable section

namespace NormMinimizingSanity

open scoped Manifold

/-- An empty space has Thurston complexity `0`: it is the union of no pieces. -/
theorem chiMinus_of_isEmpty (S : Type*) [TopologicalSpace S] [IsEmpty S] :
    Surface.chiMinus S = 0 :=
  Nat.sInf_eq_zero.2 (Or.inl ⟨0, Fin.elim0, Fin.elim0, Fin.elim0, fun j => j.elim0,
    fun i => i.elim0, Set.eq_univ_of_forall fun x => isEmptyElim x, fun j => j.elim0, by simp⟩)

/-- An empty space has no singular `n`-simplex, so its only real chain is `0`. -/
theorem realSingularChain_eq_zero_of_isEmpty (S : Type u) [TopologicalSpace S] [IsEmpty S]
    {n : ℕ} (c : (TopCat.of S).RealSingularChain n) : c = 0 := by
  ext σ
  have v : stdSimplex ℝ (Fin (n + 1)) :=
    ⟨Pi.single 0 1, single_mem_stdSimplex ℝ 0⟩
  exact isEmptyElim ((TopCat.of S).toSSetObjEquiv _ σ v : S)

/-- A map out of an empty space is two-sided: a closed embedding with the empty bicollar. -/
theorem isTwoSided_of_isEmpty {F M : Type*} [TopologicalSpace F] [TopologicalSpace M]
    [IsEmpty F] (f : C(F, M)) : f.IsTwoSided := by
  refine ⟨⟨.of_subsingleton f, ?_⟩, ⟨{
    toFun := ⟨fun p => isEmptyElim p.1, (Topology.IsOpenEmbedding.of_isEmpty _).continuous⟩
    isOpenEmbedding := Topology.IsOpenEmbedding.of_isEmpty _
    zero := fun x => isEmptyElim x }⟩⟩
  rw [Set.range_eq_empty f]
  exact isClosed_empty

/-- The zero cycle is a relative fundamental cycle of an empty space, in every degree and for
every subset: the local clauses are empty. -/
def zeroOrientingCycle (X : Type u) [TopologicalSpace X] [IsEmpty X] (A : Set X)
    (n : ℕ) : (TopCat.of X).OrientingCycle A n where
  cycle := 0
  mem_relativeCycles := Submodule.zero_mem _
  isIntegral := fun _ => ⟨0, by simp⟩
  local_ne_zero := fun x => isEmptyElim (x : X)
  local_primitive := fun x => isEmptyElim (x : X)

/-- D1: any surface of the kind with `χ₋ = 0` is norm-minimising, since `χ₋ ≥ 0` for every
competitor. -/
theorem isNormMinimizing_of_chiMinus_eq_zero {F M : Type u} [TopologicalSpace F]
    [ChartedSpace (EuclideanHalfSpace 2) F] [CompactSpace F] [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 3) M] [CompactSpace M] [T2Space M] (f : C(F, M))
    (o : (TopCat.of F).OrientingCycle ((𝓡∂ 2).boundary F) 2)
    (hM : Nonempty ((TopCat.of M).OrientingCycle ((𝓡∂ 3).boundary M) 3))
    (hk : f.IsTwoSided ∧ f '' (𝓡∂ 2).boundary F ⊆ (𝓡∂ 3).boundary M)
    (h0 : Surface.chiMinus F = 0) : f.IsNormMinimizing o hM :=
  ⟨hk, fun _ _ _ _ _ _ _ _ => h0 ▸ Nat.zero_le _⟩

/-- D2: the empty surface is norm-minimising, and its class is `0`. -/
theorem isNormMinimizing_of_isEmpty {F M : Type u} [TopologicalSpace F]
    [ChartedSpace (EuclideanHalfSpace 2) F] [CompactSpace F] [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 3) M] [CompactSpace M] [T2Space M] (f : C(F, M))
    (o : (TopCat.of F).OrientingCycle ((𝓡∂ 2).boundary F) 2)
    (hM : Nonempty ((TopCat.of M).OrientingCycle ((𝓡∂ 3).boundary M) 3))
    [IsEmpty F] :
    f.IsNormMinimizing o hM ∧
      ((TopCat.of M).relativeBoundaries ((𝓡∂ 3).boundary M) 2).mkQ
        (TopCat.pushRealChain (TopCat.ofHom f) 2 o.cycle) = 0 := by
  refine ⟨isNormMinimizing_of_chiMinus_eq_zero f o hM
    ⟨isTwoSided_of_isEmpty f, ?_⟩ (chiMinus_of_isEmpty F), ?_⟩
  · rw [Set.eq_empty_of_isEmpty ((𝓡∂ 2).boundary F), Set.image_empty]
    exact Set.empty_subset _
  · rw [realSingularChain_eq_zero_of_isEmpty F o.cycle, map_zero, map_zero]

/-- A1: an empty surface has a relative fundamental cycle, the zero cycle, so
that D2 has an orientation to speak of. -/
theorem nonempty_relativeFundamentalCycle_of_isEmpty (F : Type u) [TopologicalSpace F]
    [ChartedSpace (EuclideanHalfSpace 2) F] [IsEmpty F] :
    Nonempty ((TopCat.of F).OrientingCycle ((𝓡∂ 2).boundary F) 2) :=
  ⟨zeroOrientingCycle F _ 2⟩

/-- D5 (a pin in kind): on closed `M` (`∂M = ∅`) the notion reads as minimality in `H₂(M)`: the
class is taken modulo `relativeBoundaries ∅ 2`. -/
theorem isNormMinimizing_iff_of_boundary_eq_empty {F M : Type u} [TopologicalSpace F]
    [ChartedSpace (EuclideanHalfSpace 2) F] [CompactSpace F] [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 3) M] [CompactSpace M] [T2Space M] (f : C(F, M))
    (o : (TopCat.of F).OrientingCycle ((𝓡∂ 2).boundary F) 2)
    (hM : Nonempty ((TopCat.of M).OrientingCycle ((𝓡∂ 3).boundary M) 3))
    (hb : (𝓡∂ 3).boundary M = ∅) :
    f.IsNormMinimizing o hM ↔ (f.IsTwoSided ∧ (𝓡∂ 2).boundary F = ∅) ∧
      ∀ (F₂ : Type u) [TopologicalSpace F₂] [ChartedSpace (EuclideanHalfSpace 2) F₂]
        [CompactSpace F₂] (f₂ : C(F₂, M))
        (o₂ : (TopCat.of F₂).OrientingCycle ((𝓡∂ 2).boundary F₂) 2),
        (f₂.IsTwoSided ∧ (𝓡∂ 2).boundary F₂ = ∅) →
        TopCat.pushRealChain (TopCat.ofHom f₂) 2 o₂.cycle -
            TopCat.pushRealChain (TopCat.ofHom f) 2 o.cycle ∈
          (TopCat.of M).relativeBoundaries (∅ : Set (TopCat.of M)) 2 →
        Surface.chiMinus F ≤ Surface.chiMinus F₂ := by
  unfold ContinuousMap.IsNormMinimizing
  simp only [hb, Set.subset_empty_iff, Set.image_eq_empty, Submodule.mkQ_apply,
    Submodule.Quotient.eq]

/-- The empty space, the ambient and the surface of the degenerate inhabitant. -/
abbrev EmptySpace : Type u := PEmpty.{u + 1}

/-- The empty atlas of the empty space on the half-space of dimension `n`. -/
local instance chartedSpaceEmptySpace (n : ℕ) [NeZero n] :
    ChartedSpace (EuclideanHalfSpace n) EmptySpace.{u} :=
  ChartedSpace.empty _ _

/-- The empty 3-manifold is orientable: the zero cycle is its relative fundamental cycle. -/
theorem nonempty_fundamentalCycle_emptySpace :
    Nonempty ((TopCat.of EmptySpace.{u}).OrientingCycle
      ((𝓡∂ 3).boundary EmptySpace.{u}) 3) :=
  ⟨zeroOrientingCycle _ _ 3⟩

/-- The empty map of the empty surface into the empty 3-manifold. -/
def emptyMap : C(EmptySpace.{u}, EmptySpace.{u}) := ContinuousMap.id _

/-- Degenerate inhabitant: the empty surface, with the zero cycle as orientation, is
norm-minimising in the empty 3-manifold. -/
theorem emptyMap_isNormMinimizing :
    emptyMap.{u}.IsNormMinimizing (zeroOrientingCycle _ _ 2)
      nonempty_fundamentalCycle_emptySpace :=
  (isNormMinimizing_of_isEmpty _ _ _).1

/-- In the 3-sphere there is a two-sided closed surface of every genus `g`. It is norm-minimising
exactly when `g ≤ 1`: it bounds, so the empty surface competes with it. -/
theorem exists_isNormMinimizing_iff (g : ℕ) :
    ∃ (f : C(BoundingSurfaces.ClosedSurface g, BoundingSurfaces.ThreeSphere))
      (o : (TopCat.of (BoundingSurfaces.ClosedSurface g)).OrientingCycle
        ((𝓡∂ 2).boundary (BoundingSurfaces.ClosedSurface g)) 2),
      f.IsTwoSided ∧
        (f.IsNormMinimizing o BoundingSurfaces.nonempty_orientingCycle_threeSphere ↔ g ≤ 1) := by
  obtain ⟨f, o, hf, h0⟩ := BoundingSurfaces.exists_surface_sphere g
  have hg := BoundingSurfaces.chiMinus_closedSurface g
  refine ⟨f, o, hf.1, fun h => ?_, fun h =>
    isNormMinimizing_of_chiMinus_eq_zero f o _ hf (by omega)⟩
  let e : C(EmptySpace, BoundingSurfaces.ThreeSphere) :=
    ⟨isEmptyElim, (Topology.IsOpenEmbedding.of_isEmpty _).continuous⟩
  obtain ⟨he, he0⟩ := isNormMinimizing_of_isEmpty e (zeroOrientingCycle _ _ 2)
    BoundingSurfaces.nonempty_orientingCycle_threeSphere
  have hle := h.2 EmptySpace e _ he.1 (he0.trans h0.symm)
  rw [chiMinus_of_isEmpty EmptySpace] at hle
  omega

end NormMinimizingSanity

end
