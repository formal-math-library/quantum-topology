import Canon.Published3.SingularHomology.SmallChains
import Canon.Lemmas.SingularHomology.Basic
import Canon.Lemmas.SingularHomology.MayerVietoris
import Canon.Lemmas.SingularHomology.PairTools

/-!
# Tests for the singular chains on small simplices

The small simplices of a collection of subsets are those of its members; a path of the line from
`-1` to `2` is not small for the open half-lines `(-∞, 1)` and `(0, ∞)`, though they cover the line.
The small chains are the formal sums of small simplices. For a collection of one subset they are the
singular chains of this subset, for the collection of all points they are the singular chains of a
discrete space, and they have the homology of the space if the interiors of the members of the
collection cover it.
-/

namespace Published3.SmallChainsSanity

open CategoryTheory Limits Opposite Simplicial

universe u

section Simplices

variable {X Y : TopCat.{u}} (𝒰 : Set (Set X))

/-- A singular `0`-simplex, that is a point, is small exactly if it lies in the union of the
collection. -/
theorem point_mem_smallSimplices_iff (x : X) :
    (TopCat.toSSetObjEquiv X (op ⦋0⦌)).symm (ContinuousMap.const _ x) ∈
      (smallSimplices 𝒰).obj (op ⦋0⦌) ↔ x ∈ ⋃₀ 𝒰 := by
  constructor
  · rintro ⟨V, hV, h⟩
    exact ⟨V, hV, h ⟨Classical.arbitrary _, rfl⟩⟩
  · rintro ⟨V, hV, h⟩
    refine ⟨V, hV, ?_⟩
    rintro _ ⟨t, rfl⟩
    exact h

/-- The small simplices are the singular simplices that come from the members of the collection:
they are the union of the images of the singular simplicial sets of the members. -/
theorem smallSimplices_eq_iSup_range :
    smallSimplices 𝒰 =
      ⨆ V : 𝒰, SSet.Subcomplex.range (TopCat.toSSet.map
        (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩ : TopCat.of (V : Set X) ⟶ X)) := by
  ext n σ
  simp only [Subfunctor.iSup_obj, Set.mem_iUnion]
  constructor
  · rintro ⟨V, hV, h⟩
    obtain ⟨τ, hτ⟩ := SingularHomology.exists_toSSet_map_subspaceι_app_eq V n σ h
    exact ⟨⟨V, hV⟩, τ, hτ⟩
  · rintro ⟨⟨V, hV⟩, τ, rfl⟩
    exact ⟨V, hV, SingularHomology.range_toSSetObjEquiv_map_subspaceι V n τ⟩

/-- The small simplices are those of the theorem on small simplices. -/
theorem smallSimplices_eq_smallSubcomplex :
    smallSimplices 𝒰 = SingularHomology.smallSubcomplex X 𝒰 :=
  rfl

/-- Every singular simplex is small for a collection that contains the whole space. -/
theorem smallSimplices_eq_top (h : Set.univ ∈ 𝒰) : smallSimplices 𝒰 = ⊤ := by
  ext n σ
  exact ⟨fun _ => trivial, fun _ => ⟨Set.univ, h, Set.subset_univ _⟩⟩

/-- No singular simplex is small for the empty collection. -/
theorem smallSimplices_empty : smallSimplices (∅ : Set (Set X)) = ⊥ := by
  ext n σ
  exact ⟨fun ⟨V, hV, _⟩ => hV.elim, fun h => h.elim⟩

/-- A continuous map that carries every member of `𝒰` into a member of `𝒱` carries small simplices
to small simplices. -/
theorem map_mem_smallSimplices {𝒱 : Set (Set Y)} (f : X ⟶ Y)
    (h : ∀ V ∈ 𝒰, ∃ W ∈ 𝒱, Set.MapsTo f V W) (n : SimplexCategoryᵒᵖ)
    (σ : (TopCat.toSSet.obj X).obj n) (hσ : σ ∈ (smallSimplices 𝒰).obj n) :
    (TopCat.toSSet.map f).app n σ ∈ (smallSimplices 𝒱).obj n := by
  obtain ⟨V, hV, hσ⟩ := hσ
  obtain ⟨W, hW, hf⟩ := h V hV
  refine ⟨W, hW, ?_⟩
  rintro _ ⟨t, rfl⟩
  exact hf (hσ ⟨t, rfl⟩)

/-- The straight path `t ↦ a t₀ + b t₁` in the line, as a map of the standard `1`-simplex. -/
noncomputable def path (a b : ℝ) : C(stdSimplex ℝ (Fin 2), ℝ) where
  toFun t := a * t 0 + b * t 1
  continuous_toFun :=
    (continuous_const.mul ((continuous_apply 0).comp continuous_subtype_val)).add
      (continuous_const.mul ((continuous_apply 1).comp continuous_subtype_val))

/-- The straight path from `-1` to `2` is not small for the open cover of the line by `(-∞, 1)` and
`(0, ∞)`, because it lies in neither of the two. -/
theorem path_notMem_smallSimplices :
    (TopCat.toSSetObjEquiv (TopCat.of ℝ) (op ⦋1⦌)).symm (path (-1) 2) ∉
      (smallSimplices ({Set.Iio 1, Set.Ioi 0} : Set (Set (TopCat.of ℝ)))).obj (op ⦋1⦌) := by
  rintro ⟨V, rfl | rfl, h⟩
  · have h1 : path (-1) 2 (stdSimplex.vertex 1) ∈ Set.Iio (1 : ℝ) := h ⟨_, rfl⟩
    norm_num [path] at h1
  · have h1 : path (-1) 2 (stdSimplex.vertex 0) ∈ Set.Ioi (0 : ℝ) := h ⟨_, rfl⟩
    norm_num [path] at h1

/-- Both halves of that path are small. -/
theorem halves_mem_smallSimplices :
    (TopCat.toSSetObjEquiv (TopCat.of ℝ) (op ⦋1⦌)).symm (path (-1) (1 / 2)) ∈
      (smallSimplices ({Set.Iio 1, Set.Ioi 0} : Set (Set (TopCat.of ℝ)))).obj (op ⦋1⦌) ∧
    (TopCat.toSSetObjEquiv (TopCat.of ℝ) (op ⦋1⦌)).symm (path (1 / 2) 2) ∈
      (smallSimplices ({Set.Iio 1, Set.Ioi 0} : Set (Set (TopCat.of ℝ)))).obj (op ⦋1⦌) := by
  have hs (t : stdSimplex ℝ (Fin 2)) : 0 ≤ t 0 ∧ 0 ≤ t 1 ∧ t 0 + t 1 = 1 := by
    have h := t.2.2
    rw [Fin.sum_univ_two] at h
    exact ⟨t.2.1 0, t.2.1 1, h⟩
  constructor
  · refine ⟨Set.Iio 1, Or.inl rfl, ?_⟩
    rintro _ ⟨t, rfl⟩
    obtain ⟨h0, h1, h⟩ := hs t
    show (-1 : ℝ) * t 0 + 1 / 2 * t 1 < 1
    linarith
  · refine ⟨Set.Ioi 0, Or.inr rfl, ?_⟩
    rintro _ ⟨t, rfl⟩
    obtain ⟨h0, h1, h⟩ := hs t
    show (0 : ℝ) < 1 / 2 * t 0 + 2 * t 1
    linarith

end Simplices

section Chains

variable (R : Type u) [CommRing R] {X : TopCat.{u}} (𝒰 : Set (Set X))

/-- The small `n`-chains are the finite formal sums of small `n`-simplices: they form the free
module on these simplices. -/
theorem nonempty_smallChains_linearEquiv (n : ℕ) :
    Nonempty ((smallChains R 𝒰).X n ≃ₗ[R] ((smallSimplices 𝒰).obj (op ⦋n⦌) →₀ R)) :=
  ⟨AlgebraicTopology.sigmaConstLinearEquivFinsupp ((smallSimplices 𝒰).toSSet.obj (op ⦋n⦌))
    (ModuleCat.of R R)⟩

/-- There are no small chains but `0` for the empty collection. -/
theorem subsingleton_smallChains_empty (n : ℕ) :
    Subsingleton ((smallChains R (∅ : Set (Set X))).X n) := by
  obtain ⟨e⟩ := nonempty_smallChains_linearEquiv R (∅ : Set (Set X)) n
  have : IsEmpty ((smallSimplices (∅ : Set (Set X))).obj (op ⦋n⦌)) :=
    ⟨fun ⟨_, _, hV, _⟩ => hV⟩
  exact e.toEquiv.subsingleton

/-- The small chains for a collection of one subset `V` form the singular chain complex of `V`. -/
theorem nonempty_smallChains_singleton_iso (V : Set X) :
    Nonempty (smallChains R {V} ≅ (TopCat.singularChainComplex R).obj (TopCat.of V)) := by
  let f : TopCat.of V ⟶ X := TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩
  have hf : Mono f := (TopCat.mono_iff_injective f).2 Subtype.val_injective
  have h : smallSimplices {V} = SSet.Subcomplex.range (TopCat.toSSet.map f) := by
    ext n σ
    constructor
    · rintro ⟨_, rfl, h⟩
      exact SingularHomology.exists_toSSet_map_subspaceι_app_eq _ n σ h
    · rintro ⟨τ, rfl⟩
      exact ⟨V, rfl, SingularHomology.range_toSSetObjEquiv_map_subspaceι V n τ⟩
  rw [smallChains, h]
  exact ⟨((SSet.chainComplexFunctor _).obj (ModuleCat.of R R)).mapIso
    (asIso (SSet.Subcomplex.toRange (TopCat.toSSet.map f))).symm⟩

/-- For the collection of the points of `X` only the constant simplices are small. The small chains
are then the singular chains of the discrete space of these points, and the zeroth homology is free
on the points, whether paths join them or not. -/
theorem nonempty_homology_zero_smallChains_points_linearEquiv :
    Nonempty ((smallChains R (Set.range ({·} : X → Set X))).homology 0 ≃ₗ[R] (X →₀ R)) := by
  let f := TopCat.adj₁.counit.app X
  have hf : Mono f := (TopCat.mono_iff_injective f).2 fun _ _ h => h
  have h : smallSimplices (Set.range ({·} : X → Set X)) =
      SSet.Subcomplex.range (TopCat.toSSet.map f) := by
    ext n σ
    constructor
    · rintro ⟨_, ⟨x, rfl⟩, h⟩
      refine ⟨(TopCat.toSSetObjEquiv _ n).symm (ContinuousMap.const _ x), ?_⟩
      apply (TopCat.toSSetObjEquiv X n).injective
      ext t
      exact (h ⟨t, rfl⟩).symm
    · rintro ⟨τ, rfl⟩
      refine ⟨_, ⟨TopCat.toSSetObjEquiv _ n τ (Classical.arbitrary _), rfl⟩, ?_⟩
      rintro _ ⟨t, rfl⟩
      exact PreconnectedSpace.constant inferInstance (Y := TopCat.discrete.obj X)
        (TopCat.toSSetObjEquiv _ n τ).continuous
  rw [smallChains, h]
  let i := ((SSet.chainComplexFunctor _).obj (ModuleCat.of R R)).mapIso
    (asIso (SSet.Subcomplex.toRange (TopCat.toSSet.map f))).symm
  exact ⟨((HomologicalComplex.homologyFunctor _ _ 0).mapIso i).toLinearEquiv.trans
    (AlgebraicTopology.singularHomologyZeroLinearEquivOfTotallyDisconnected (ModuleCat.of R R)
      (TopCat.discrete.obj X))⟩

/-- The theorem on small simplices: if the interiors of the members of `𝒰` cover the space, the
small chains have the homology of the space. -/
theorem nonempty_homology_smallChains_iso (h : ⋃ V ∈ 𝒰, interior V = Set.univ) (n : ℕ) :
    Nonempty ((smallChains R 𝒰).homology n ≅ (TopCat.singularHomology R n).obj X) :=
  ⟨(SingularHomology.smallSimplicesHomotopyEquiv X 𝒰 h (ModuleCat.of R R)).toHomologyIso n⟩

end Chains

end Published3.SmallChainsSanity
