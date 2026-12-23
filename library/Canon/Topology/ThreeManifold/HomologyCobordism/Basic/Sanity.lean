import Canon.Topology.ThreeManifold.HomologyCobordism.Basic
import Canon.Skein.Surface.ThickenedOrientation
import Mathlib.AlgebraicTopology.SingularHomology.HomologyZero

open Set CategoryTheory Limits AlgebraicTopology Topology unitInterval
open scoped Manifold ContDiff

noncomputable section

/-- The empty surface as a charted space over `E²` (Mathlib's `ChartedSpace.empty`). -/
local instance HomologyCobordism.emptySurfaceChartedSpace :
    ChartedSpace (EuclideanSpace ℝ (Fin 2)) Empty :=
  ChartedSpace.empty _ _

/-- The model space `E²` of a surface has dimension 2. -/
local instance HomologyCobordism.fact_finrank_euclideanSpace_two :
    Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2) :=
  ⟨by simp⟩

namespace HomologyCobordism

section Helpers

/-- `H₀(∅) = 0`. -/
theorem isZero_integralSingularHomology_zero_empty :
    IsZero (integralSingularHomology 0 Empty) := by
  refine IsZero.of_iso ?_ (TopCat.singularHomology₀Iso (TopCat.of Empty) _)
  have : IsEmpty (ZerothHomotopy (TopCat.of Empty)) :=
    ⟨fun x => Quotient.inductionOn x fun e => (e : Empty).elim⟩
  exact (IsZero.iff_id_eq_zero _).2 (Sigma.hom_ext _ _ fun b => isEmptyElim b)

/-- `H₀(pt) ≠ 0`. -/
theorem not_isZero_integralSingularHomology_zero_unit :
    ¬ IsZero (integralSingularHomology 0 Unit) := by
  intro h
  have h' : IsZero (AddCommGrpCat.of (ULift ℤ)) :=
    h.of_iso (asIso (TopCat.singularHomology₀ε (TopCat.of Unit) _)).symm
  have := congrArg (fun f => f.hom (ULift.up (1 : ℤ))) ((IsZero.iff_id_eq_zero _).1 h')
  simpa only [AddCommGrpCat.hom_id, AddMonoidHom.id_apply, AddCommGrpCat.hom_zero,
    AddMonoidHom.zero_apply, ULift.zero_down, one_ne_zero] using congrArg ULift.down this

/-- A space receiving an `H₀`-isomorphism from `∅` is empty. -/
theorem isEmpty_of_isIso_homologyMap_zero {Y : Type} [TopologicalSpace Y] (f : C(Empty, Y))
    (hf : IsIso (f.homologyMap 0)) : IsEmpty Y := by
  refine ⟨fun y => not_isZero_integralSingularHomology_zero_unit ?_⟩
  have hY : IsZero (integralSingularHomology 0 Y) :=
    isZero_integralSingularHomology_zero_empty.of_iso (asIso (f.homologyMap 0)).symm
  have e := ((singularHomologyFunctor AddCommGrpCat 0).obj
    (AddCommGrpCat.of (ULift ℤ))).map_comp (TopCat.ofHom (ContinuousMap.const Unit y))
      (TopCat.ofHom (ContinuousMap.const Y ()))
  refine (IsZero.iff_id_eq_zero _).2 ?_
  have hid : TopCat.ofHom (ContinuousMap.const Unit y) ≫
      TopCat.ofHom (ContinuousMap.const Y ()) = 𝟙 (TopCat.of Unit) := rfl
  rw [hid, CategoryTheory.Functor.map_id] at e
  rw [e, hY.eq_of_src (((singularHomologyFunctor AddCommGrpCat 0).obj _).map _) 0, comp_zero]

/-- `(g ∘ f)_* = g_* ∘ f_*`. -/
theorem homologyMap_comp {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] (f : C(X, Y)) (g : C(Y, Z)) (n : ℕ) :
    (g.comp f).homologyMap n = f.homologyMap n ≫ g.homologyMap n :=
  Functor.map_comp _ (TopCat.ofHom f) (TopCat.ofHom g)

/-- `id_* = id`. -/
theorem homologyMap_id (X : Type) [TopologicalSpace X] (n : ℕ) :
    (ContinuousMap.id X).homologyMap n = 𝟙 _ :=
  CategoryTheory.Functor.map_id _ (TopCat.of X)

/-- Homotopic maps induce the same map on `H_n`. -/
theorem homologyMap_eq_of_homotopy {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {f g : C(X, Y)} (H : ContinuousMap.Homotopy f g) (n : ℕ) :
    f.homologyMap n = g.homologyMap n :=
  TopCat.Homotopy.congr_homologyMap_singularChainComplexFunctor (f := TopCat.ofHom f)
    (g := TopCat.ofHom g) H (AddCommGrpCat.of (ULift ℤ)) n

/-- The slice `x ↦ (x, s)` of `X × [0,1]`. -/
def slice (X : Type) [TopologicalSpace X] (s : I) : C(X, X × I) :=
  ⟨fun x => (x, s), continuous_id.prodMk continuous_const⟩

/-- The slice inclusion `x ↦ (x, s)` of `X` in `X × [0,1]` is an isomorphism on every
`H_n` (homotopy invariance: the projection is a homotopy inverse, by the straight-line homotopy
in the interval). -/
theorem isIso_homologyMap_slice (X : Type) [TopologicalSpace X] (s : I) (n : ℕ) :
    IsIso ((slice X s).homologyMap n) := by
  have h1 : (slice X s).homologyMap n ≫
      (⟨Prod.fst, continuous_fst⟩ : C(X × I, X)).homologyMap n = 𝟙 _ := by
    rw [← homologyMap_comp]
    exact homologyMap_id X n
  have H : ContinuousMap.Homotopy
      ((slice X s).comp (⟨Prod.fst, continuous_fst⟩ : C(X × I, X))) (ContinuousMap.id (X × I)) :=
    { toFun := fun p => (p.2.1, Set.projIcc (0 : ℝ) 1 zero_le_one
        ((1 - (p.1 : ℝ)) * (s : ℝ) + (p.1 : ℝ) * (p.2.2 : ℝ)))
      continuous_toFun := by
        have hc : Continuous fun p : I × (X × I) =>
            (1 - (p.1 : ℝ)) * (s : ℝ) + (p.1 : ℝ) * (p.2.2 : ℝ) := by fun_prop
        exact (continuous_fst.comp continuous_snd).prodMk (continuous_projIcc.comp hc)
      map_zero_left := fun p => by
        refine Prod.ext rfl ?_
        show Set.projIcc (0 : ℝ) 1 zero_le_one
          ((1 - ((0 : I) : ℝ)) * (s : ℝ) + ((0 : I) : ℝ) * (p.2 : ℝ)) = s
        have e : (1 - ((0 : I) : ℝ)) * (s : ℝ) + ((0 : I) : ℝ) * (p.2 : ℝ) = (s : ℝ) := by
          have h0 : ((0 : I) : ℝ) = 0 := rfl
          rw [h0]; ring
        rw [e, Set.projIcc_val]
      map_one_left := fun p => by
        refine Prod.ext rfl ?_
        show Set.projIcc (0 : ℝ) 1 zero_le_one
          ((1 - ((1 : I) : ℝ)) * (s : ℝ) + ((1 : I) : ℝ) * (p.2 : ℝ)) = p.2
        have e : (1 - ((1 : I) : ℝ)) * (s : ℝ) + ((1 : I) : ℝ) * (p.2 : ℝ) = (p.2 : ℝ) := by
          have h1 : ((1 : I) : ℝ) = 1 := rfl
          rw [h1]; ring
        rw [e, Set.projIcc_val] }
  have h2 : (⟨Prod.fst, continuous_fst⟩ : C(X × I, X)).homologyMap n ≫
      (slice X s).homologyMap n = 𝟙 _ := by
    rw [← homologyMap_comp, homologyMap_eq_of_homotopy H n]
    exact homologyMap_id (X × I) n
  exact ⟨⟨_, h1, h2⟩⟩

/-- A map out of an empty space. -/
def ofIsEmpty (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y] [IsEmpty X] : C(X, Y) :=
  ⟨isEmptyElim, continuous_of_discreteTopology⟩

/-- The diffeomorphism between two empty manifolds. -/
def diffeomorphOfIsEmpty {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] (J : ModelWithCorners ℝ E H) (X Y : Type) [TopologicalSpace X]
    [ChartedSpace H X] [TopologicalSpace Y] [ChartedSpace H Y] [IsEmpty X] [IsEmpty Y] :
    Diffeomorph J J X Y ∞ :=
  ⟨Equiv.equivOfIsEmpty X Y, fun x => isEmptyElim x, fun y => isEmptyElim y⟩

/-- The orientation of `∅ × [0,1]`, the thickening of the empty surface (there is no
point to orient). It has no oriented cube chart. -/
def emptyThickeningOrientation : ManifoldOrientation ((𝓡 2).prod (𝓡∂ 1)) (Empty × I) :=
  ⟨fun x => x.1.elim, fun x => x.1.elim⟩

end Helpers

section Boundary

variable {EF : Type*} [NormedAddCommGroup EF] [NormedSpace ℝ EF]
  {HF : Type*} [TopologicalSpace HF] (IF : ModelWithCorners ℝ EF HF)
  (F : Type) [TopologicalSpace F] [ChartedSpace HF F]

/-- `∂(Σ × [0,1]) = Σ × {0, 1} ∪ ∂Σ × [0,1]` is the boundary of the product manifold `Σ × [0,1]`
for the product model (corners included). -/
theorem cylinderBoundary_eq_boundary :
    cylinderBoundary IF F = (IF.prod (𝓡∂ 1)).boundary (F × I) := by
  have : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
  have hI : (𝓡∂ 1).boundary (Icc (0 : ℝ) 1) = {⊥, ⊤} := boundary_Icc
  have h0 : ∀ t : I, t ∈ (𝓡∂ 1).boundary (Icc (0 : ℝ) 1) ↔ t = 0 ∨ t = 1 := by
    intro t
    rw [hI]
    constructor
    · rintro (h | h)
      · exact Or.inl (Subtype.ext (congrArg Subtype.val h))
      · exact Or.inr (Subtype.ext (congrArg Subtype.val h))
    · rintro (h | h)
      · exact Or.inl (Subtype.ext (congrArg Subtype.val h))
      · exact Or.inr (Subtype.ext (congrArg Subtype.val h))
  rw [ModelWithCorners.boundary_prod]
  ext ⟨x, t⟩
  constructor
  · rintro (h | h | h)
    · exact Or.inl ⟨trivial, (h0 t).2 (Or.inl h)⟩
    · exact Or.inl ⟨trivial, (h0 t).2 (Or.inr h)⟩
    · exact Or.inr ⟨h, trivial⟩
  · rintro (⟨-, h⟩ | ⟨h, -⟩)
    · rcases (h0 t).1 h with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)

end Boundary

variable {EF : Type*} [NormedAddCommGroup EF] [NormedSpace ℝ EF] [FiniteDimensional ℝ EF]
  {HF : Type*} [TopologicalSpace HF] {IF : ModelWithCorners ℝ EF HF}
  {F : Type} [TopologicalSpace F] [ChartedSpace HF F] [IsManifold IF ∞ F]
  [SecondCountableTopology F] [Fact (Module.finrank ℝ EF = 2)]
  {o : ManifoldOrientation (IF.prod (𝓡∂ 1)) (F × I)}

/-- The unit `1_Σ = (Σ × [0, 1], id)` of habiro-claspers, §8.5, p. 77, over a compact Hausdorff
smooth surface with an orientation `o` of `Σ × [0,1]`. The carrier is the product with its product
charts and the orientation is `o`. The map `φ` is the inclusion of `∂(Σ × [0,1])`. The
neighbourhood of the boundary on which `φ` extends to a diffeomorphism is the whole product,
with the identity as the extension. -/
def unit (F : Type) [TopologicalSpace F] [ChartedSpace HF F] [IsManifold IF ∞ F]
    [SecondCountableTopology F] [Fact (Module.finrank ℝ EF = 2)] [CompactSpace F] [T2Space F]
    (o : ManifoldOrientation (IF.prod (𝓡∂ 1)) (F × I)) : HomologyCobordism F o where
  carrier := F × I
  orientation := o
  boundaryMap := ⟨Subtype.val, continuous_subtype_val⟩
  isEmbedding_boundaryMap := IsEmbedding.subtypeVal
  range_boundaryMap := Subtype.range_coe.trans (cylinderBoundary_eq_boundary IF F)
  isIso_bottom n _ := isIso_homologyMap_slice F 0 n
  isIso_top n _ := isIso_homologyMap_slice F 1 n
  exists_collar := ⟨univ, id, id, isOpen_univ, subset_univ _, by rw [image_id]; exact isOpen_univ,
    contMDiffOn_id, contMDiffOn_id, fun _ _ => rfl, fun _ => rfl,
    fun _ hβ _ _ h => Set.mem_of_eq_of_mem (ContinuousMap.ext h) hβ⟩

/-- The carrier of the unit is the product `Σ × [0,1]`. -/
theorem unit_carrier [CompactSpace F] [T2Space F] : (unit F o).carrier = (F × I) :=
  rfl

/-- The unit over a non-empty surface is not empty. -/
theorem nonempty_unit [CompactSpace F] [T2Space F] [Nonempty F] : Nonempty (unit F o) :=
  ⟨((Classical.arbitrary F, 0) : F × I)⟩

/-- The unit `1_Σ` is the mapping cylinder of the identity (through the identity of `Σ × [0,1]`). -/
theorem isMappingCylinder_unit [CompactSpace F] [T2Space F] :
    (unit F o).IsMappingCylinder (.refl F) :=
  ⟨Diffeomorph.refl _ _ _, fun _ hβ => Set.mem_of_eq_of_mem (ContinuousMap.ext fun _ => rfl) hβ,
    fun _ => rfl, fun _ _ => rfl⟩

/-- The degenerate witness: the unit over the empty surface `Σ = ∅`, every parameter concrete (`o`
the empty orientation of `∅ × [0,1]`). It is the only cobordism of `∅` (`isEmpty_of_empty`). -/
def emptyCobordism : HomologyCobordism Empty emptyThickeningOrientation :=
  unit Empty _

/-- Over the empty surface every homology cobordism is empty (`i₀` is an isomorphism on `H₀`). -/
theorem isEmpty_of_empty {o : ManifoldOrientation ((𝓡 2).prod (𝓡∂ 1)) (Empty × I)}
    (C : HomologyCobordism Empty o) : IsEmpty C :=
  isEmpty_of_isIso_homologyMap_zero C.bottom (C.isIso_bottom 0 zero_le_one)

/-- The empty surface has a homology cobordism, the empty one. -/
theorem nonempty_empty (o : ManifoldOrientation ((𝓡 2).prod (𝓡∂ 1)) (Empty × I)) :
    Nonempty (HomologyCobordism Empty o) :=
  ⟨unit Empty o⟩

/-- The ends `i₀(Σ)` and `i₁(Σ)` of a homology cobordism are disjoint (`φ` is injective). -/
theorem disjoint_range_bottom_top (C : HomologyCobordism F o) :
    Disjoint (range C.bottom) (range C.top) := by
  rw [Set.disjoint_left]
  rintro _ ⟨x, rfl⟩ ⟨y, hy⟩
  have := congrArg (fun p : cylinderBoundary IF F => ((p : F × I).2 : ℝ))
    (C.isEmbedding_boundaryMap.injective (a₁ := cylinderTop y) (a₂ := cylinderBottom x) hy)
  exact absurd (this : (1 : ℝ) = 0) one_ne_zero

/-- `C` is homologically trivial exactly when `(i₀)_* = (i₁)_*` on `H₁`. -/
theorem isHomologicallyTrivial_iff (C : HomologyCobordism F o) :
    C.IsHomologicallyTrivial ↔ C.bottom.homologyMap 1 = C.top.homologyMap 1 := by
  have := C.isIso_top 1 le_rfl
  rw [IsHomologicallyTrivial, IsIso.comp_inv_eq, Category.id_comp]

/-- Equivalent homology cobordisms are both homologically trivial or both not. -/
theorem isHomologicallyTrivial_congr {C D : HomologyCobordism F o} (e : C ≈ D) :
    C.IsHomologicallyTrivial ↔ D.IsHomologicallyTrivial := by
  have key : ∀ {C D : HomologyCobordism F o}, C ≈ D →
      C.IsHomologicallyTrivial → D.IsHomologicallyTrivial := by
    rintro C D ⟨Φ, -, hm⟩ hC
    have hb : D.bottom = (Φ.toHomeomorph : C(C, D)).comp C.bottom :=
      ContinuousMap.ext fun x => hm (cylinderBottom x)
    have ht : D.top = (Φ.toHomeomorph : C(C, D)).comp C.top :=
      ContinuousMap.ext fun x => hm (cylinderTop x)
    rw [isHomologicallyTrivial_iff] at hC ⊢
    rw [hb, ht, homologyMap_comp C.bottom, homologyMap_comp C.top, hC]
  exact ⟨key e, key (Setoid.symm e)⟩

/-- Over the empty surface all homology cobordisms are equivalent. -/
theorem subsingleton_quotient_empty (o : ManifoldOrientation ((𝓡 2).prod (𝓡∂ 1)) (Empty × I)) :
    Subsingleton (Quotient (HomologyCobordism.setoid (F := Empty) (o := o))) := by
  refine ⟨fun a b => Quotient.inductionOn₂ a b fun C D => Quotient.sound ?_⟩
  have := C.isEmpty_of_empty; have := D.isEmpty_of_empty
  exact ⟨diffeomorphOfIsEmpty _ _ _, fun β => isEmptyElim (β SkeinCube.center),
    fun p => p.1.1.elim⟩

/-- In `C₁C₂` the top is the top of `C₁` and the bottom the bottom of `C₂`. -/
theorem exists_top_bottom_of_isComposition {C₁ C₂ D : HomologyCobordism F o}
    (hD : C₁.IsComposition C₂ D) : ∃ (i : C(C₁, D)) (j : C(C₂, D)),
      ∀ z, D.top z = i (C₁.top z) ∧ D.bottom z = j (C₂.bottom z) := by
  obtain ⟨i, j, -, -, -, -, hi, hj, -, -⟩ := hD
  exact ⟨i, j, fun z =>
    ⟨hi (cylinderTop z) (cylinderTop z)
      ⟨rfl, by show ((1 : I) : ℝ) = 2 * ((1 : I) : ℝ) - 1; norm_num⟩,
    hj (cylinderBottom z) (cylinderBottom z)
      ⟨rfl, by show ((0 : I) : ℝ) = 2 * ((0 : I) : ℝ); norm_num⟩⟩⟩

/-- A composition of homologically trivial cobordisms is homologically trivial. -/
theorem isHomologicallyTrivial_of_isComposition {C₁ C₂ D : HomologyCobordism F o}
    (hD : C₁.IsComposition C₂ D) (h₁ : C₁.IsHomologicallyTrivial)
    (h₂ : C₂.IsHomologicallyTrivial) : D.IsHomologicallyTrivial := by
  obtain ⟨i, j, -, -, -, hij, hi, hj, -, -⟩ := hD
  have eb : D.bottom = j.comp C₂.bottom :=
    ContinuousMap.ext fun x => hj (cylinderBottom x) (cylinderBottom x)
      ⟨rfl, by show ((0 : I) : ℝ) = 2 * ((0 : I) : ℝ); norm_num⟩
  have et : D.top = i.comp C₁.top :=
    ContinuousMap.ext fun x => hi (cylinderTop x) (cylinderTop x)
      ⟨rfl, by show ((1 : I) : ℝ) = 2 * ((1 : I) : ℝ) - 1; norm_num⟩
  have eg : j.comp C₂.top = i.comp C₁.bottom :=
    ContinuousMap.ext fun z => ((hij _ _).2 ⟨z, rfl, rfl⟩).symm
  rw [isHomologicallyTrivial_iff] at h₁ h₂ ⊢
  rw [eb, et, homologyMap_comp C₂.bottom j, h₂, ← homologyMap_comp C₂.top j, eg,
    homologyMap_comp C₁.bottom i, h₁, ← homologyMap_comp C₁.top i]

/-- The mapping cylinder `M_h` is homologically trivial iff `h` acts trivially on `H₁(Σ; ℤ)`. -/
theorem isHomologicallyTrivial_iff_of_isMappingCylinder {h : F ≃ₜ F}
    {C : HomologyCobordism F o} (hC : C.IsMappingCylinder h) :
    C.IsHomologicallyTrivial ↔ (h : C(F, F)).homologyMap 1 = 𝟙 _ := by
  obtain ⟨Ψ, -, h0, h1⟩ := hC
  let g : C(F, C) := (Ψ.toHomeomorph : C(F × I, C)).comp (slice F 0)
  have hb : C.bottom = g.comp h := ContinuousMap.ext h0
  have hg : g.homologyMap 1 = C.top.homologyMap 1 :=
    homologyMap_eq_of_homotopy (f := g) (g := C.top)
    { toFun := fun tx => Ψ tx.swap, continuous_toFun := Ψ.continuous.comp continuous_swap
      map_zero_left := fun x => rfl
      map_one_left := fun x => (h1 (cylinderTop x)
        (fun e => (one_ne_zero : (1 : ℝ) ≠ 0) (congrArg Subtype.val e))).symm } 1
  have := C.isIso_top 1 le_rfl
  rw [isHomologicallyTrivial_iff, hb, homologyMap_comp (h : C(F, F)) g, hg]
  exact ⟨fun e => (cancel_mono _).1 (e.trans (Category.id_comp _).symm),
    fun e => by rw [e, Category.id_comp]⟩

/-- The trivial cobordism `1_Σ` is homologically trivial. -/
theorem isHomologicallyTrivial_of_isMappingCylinder_refl {C : HomologyCobordism F o}
    (hC : C.IsMappingCylinder (.refl F)) : C.IsHomologicallyTrivial :=
  (isHomologicallyTrivial_iff_of_isMappingCylinder hC).2
    (CategoryTheory.Functor.map_id _ (TopCat.of F))

/-- The unit `(Σ × [0,1], id)` is homologically trivial. -/
theorem isHomologicallyTrivial_unit [CompactSpace F] [T2Space F] :
    (unit F o).IsHomologicallyTrivial :=
  isHomologicallyTrivial_of_isMappingCylinder_refl isMappingCylinder_unit

end HomologyCobordism

namespace HomologyCobordismMonoid

open HomologyCobordism

variable {EF : Type*} [NormedAddCommGroup EF] [NormedSpace ℝ EF] [FiniteDimensional ℝ EF]
  {HF : Type*} [TopologicalSpace HF] {IF : ModelWithCorners ℝ EF HF}
  {F : Type} [TopologicalSpace F] [ChartedSpace HF F] [IsManifold IF ∞ F]
  [SecondCountableTopology F] [Fact (Module.finrank ℝ EF = 2)]
  {o : ManifoldOrientation (IF.prod (𝓡∂ 1)) (F × I)}

/-- There is at most one monoid `C(Σ)`: its product is forced by composition. -/
theorem subsingleton : Subsingleton (HomologyCobordismMonoid F o) := by
  refine ⟨fun M₁ M₂ => ?_⟩
  obtain ⟨m₁, e₁, h₁, _, _⟩ := M₁
  obtain ⟨m₂, _, h₂, _, _⟩ := M₂
  obtain rfl : m₁ = m₂ := Monoid.ext <| funext₂ fun a b =>
    Quotient.inductionOn₂ a b fun C₁ C₂ => by
      obtain ⟨D, hD⟩ := e₁ C₁ C₂
      exact (h₁ _ _ _ hD).trans (h₂ _ _ _ hD).symm
  rfl

/-- In `C(Σ)`, `[C₁][C₂]` is the class of `C₁C₂` (`C₁` on top), not of `C₂C₁`. -/
theorem mul_mk (M : HomologyCobordismMonoid F o) {C₁ C₂ D : HomologyCobordism F o}
    (hD : C₁.IsComposition C₂ D) :
    @HMul.hMul M.Elem M.Elem M.Elem _ (Quotient.mk _ C₁) (Quotient.mk _ C₂) = Quotient.mk _ D :=
  M.mul_eq C₁ C₂ D hD

/-- In `C(Σ)` over a compact Hausdorff surface the unit is the class of the printed unit
`(Σ × [0,1], id)`. -/
theorem one_eq_mk_unit [CompactSpace F] [T2Space F] (M : HomologyCobordismMonoid F o) :
    (1 : M.Elem) = Quotient.mk _ (unit F o) :=
  M.one_eq _ isMappingCylinder_unit

/-- `C(∅)`, the trivial monoid on the class of the empty cobordism. -/
def emptyMonoid (o : ManifoldOrientation ((𝓡 2).prod (𝓡∂ 1)) (Empty × I)) :
    HomologyCobordismMonoid Empty o := by
  have := subsingleton_quotient_empty o
  refine
    { toMonoid := { mul := fun a _ => a, one := Quotient.mk _ (unit Empty o),
                    mul_assoc := fun _ _ _ => rfl, one_mul := fun _ => Subsingleton.elim _ _,
                    mul_one := fun _ => rfl }
      exists_isComposition := fun C₁ C₂ => ⟨unit Empty o, ?_⟩
      mul_eq := fun _ _ _ _ => Subsingleton.elim _ _
      exists_isMappingCylinder_refl := ⟨_, isMappingCylinder_unit (F := Empty) (o := o)⟩
      one_eq := fun _ _ => Subsingleton.elim _ _ }
  have := C₁.isEmpty_of_empty; have := C₂.isEmpty_of_empty
  have := (unit Empty o).isEmpty_of_empty
  exact ⟨ofIsEmpty _ _, ofIsEmpty _ _, .of_subsingleton _, .of_subsingleton _,
    Set.ext fun x => isEmptyElim x, fun x => isEmptyElim x, fun p => p.1.1.elim,
    fun p => p.1.1.elim, fun β _ => isEmptyElim (β SkeinCube.center),
    fun β _ => isEmptyElim (β SkeinCube.center)⟩

/-- `C(∅)` exists: the trivial monoid on the class of the empty cobordism. -/
theorem nonempty_empty (o : ManifoldOrientation ((𝓡 2).prod (𝓡∂ 1)) (Empty × I)) :
    Nonempty (HomologyCobordismMonoid Empty o) :=
  ⟨emptyMonoid o⟩

/-- The degenerate witness: `C(∅)` at the empty orientation of `∅ × [0,1]`, the trivial monoid on
the one class `[1_∅]`. -/
def emptyCobordismMonoid : HomologyCobordismMonoid Empty emptyThickeningOrientation :=
  emptyMonoid _

/-- `[C] ∈ C₁(Σ)` exactly when `C` is homologically trivial. -/
theorem mk_mem_homologicallyTrivial_iff (M : HomologyCobordismMonoid F o)
    (C : HomologyCobordism F o) :
    (Quotient.mk _ C : M.Elem) ∈ M.homologicallyTrivial ↔ C.IsHomologicallyTrivial := by
  constructor
  · rintro ⟨D, hD, h⟩
    exact (isHomologicallyTrivial_congr (Quotient.exact hD)).1 h
  · exact fun h => Exists.intro C ⟨rfl, h⟩

/-- The mapping cylinder of a homeomorphism acting trivially on `H₁(Σ; ℤ)` lies in `C₁(Σ)`. -/
theorem mk_mem_homologicallyTrivial_of_isMappingCylinder (M : HomologyCobordismMonoid F o)
    {h : F ≃ₜ F} {C : HomologyCobordism F o} (hC : C.IsMappingCylinder h)
    (hh : (h : C(F, F)).homologyMap 1 = 𝟙 _) :
    (Quotient.mk _ C : M.Elem) ∈ M.homologicallyTrivial :=
  (mk_mem_homologicallyTrivial_iff M C).2
    ((isHomologicallyTrivial_iff_of_isMappingCylinder hC).2 hh)

end HomologyCobordismMonoid

namespace HomologyCobordism.Cylinder

open HomologyCobordism

variable {EF : Type*} [NormedAddCommGroup EF] [NormedSpace ℝ EF] [FiniteDimensional ℝ EF]
  {HF : Type*} [TopologicalSpace HF] {IF : ModelWithCorners ℝ EF HF}
  {F : Type} [TopologicalSpace F] [ChartedSpace HF F] [IsManifold IF ∞ F]
  [SecondCountableTopology F] [Fact (Module.finrank ℝ EF = 2)]
  {o : ManifoldOrientation (IF.prod (𝓡∂ 1)) (F × I)}

/-- The unit `(Σ × [0,1], id)` as a homology cylinder. -/
def unit (F : Type) [TopologicalSpace F] [ChartedSpace HF F] [IsManifold IF ∞ F]
    [SecondCountableTopology F] [Fact (Module.finrank ℝ EF = 2)] [CompactSpace F] [T2Space F]
    (o : ManifoldOrientation (IF.prod (𝓡∂ 1)) (F × I)) : HomologyCobordism.Cylinder F o :=
  ⟨HomologyCobordism.unit F o, isHomologicallyTrivial_unit⟩

/-- A homology cylinder is homologically trivial: `i₁` and `i₀` agree on `H₁`. -/
theorem homologyMap_top_eq_bottom (C : HomologyCobordism.Cylinder F o) :
    C.1.top.homologyMap 1 = C.1.bottom.homologyMap 1 :=
  ((isHomologicallyTrivial_iff C.1).1 C.2).symm

/-- Equivalent homology cylinders have homeomorphic carriers, compatibly with `i₀`. -/
theorem exists_homeomorph_of_equiv {C D : HomologyCobordism.Cylinder F o} (h : C ≈ D) :
    ∃ e : C.1 ≃ₜ D.1, ∀ x, e (C.1.bottom x) = D.1.bottom x := by
  obtain ⟨Φ, -, hm⟩ := h
  exact ⟨Φ.toHomeomorph, fun x => (hm (cylinderBottom x)).symm⟩

/-- In `C` stacked above `C'`, the top of the stack is the top of `C` (and not of `C'`). -/
theorem top_mem_range_of_isStacking {C C' D : HomologyCobordism.Cylinder F o}
    (hD : IsStacking C C' D) : ∃ i : C(C.1, D.1), ∀ z, D.1.top z = i (C.1.top z) := by
  obtain ⟨i, _, h⟩ := exists_top_bottom_of_isComposition hD
  exact ⟨i, fun z => (h z).1⟩

/-- The degenerate witness: the empty homology cylinder over the empty surface. -/
def emptyClosed : HomologyCobordism.Cylinder Empty emptyThickeningOrientation :=
  unit Empty _

end HomologyCobordism.Cylinder

namespace HomologyCylinderMonoid

/-- The product of `H(F)` is stacking `[C]` above `[C']`, and a stacking of homology cylinders is
in `H(F)`. -/
theorem mul_mk {EF : Type*} [NormedAddCommGroup EF] [NormedSpace ℝ EF]
    [FiniteDimensional ℝ EF] {HF : Type*} [TopologicalSpace HF] {IF : ModelWithCorners ℝ EF HF}
    {F : Type} [TopologicalSpace F] [ChartedSpace HF F] [IsManifold IF ∞ F]
    [SecondCountableTopology F] [Fact (Module.finrank ℝ EF = 2)]
    {o : ManifoldOrientation (IF.prod (𝓡∂ 1)) (F × I)} (M : HomologyCobordismMonoid F o)
    {C C' D : HomologyCobordism.Cylinder F o} (hD : HomologyCobordism.Cylinder.IsStacking C C' D) :
    @HMul.hMul M.Elem M.Elem M.Elem _ (Quotient.mk _ C.1) (Quotient.mk _ C'.1) =
        Quotient.mk _ D.1 ∧
      (Quotient.mk _ D.1 : M.Elem) ∈ HomologyCylinderMonoid M :=
  ⟨M.mul_eq C.1 C'.1 D.1 hD, (HomologyCobordismMonoid.mk_mem_homologicallyTrivial_iff M D.1).2 D.2⟩

/-- `H(∅)`, the homology cylinder monoid over the empty surface, contains the class of the empty
cylinder. -/
theorem mk_emptyClosed_mem :
    (Quotient.mk _ HomologyCobordism.Cylinder.emptyClosed.1 :
        HomologyCobordismMonoid.emptyCobordismMonoid.Elem) ∈
      HomologyCylinderMonoid HomologyCobordismMonoid.emptyCobordismMonoid :=
  (HomologyCobordismMonoid.mk_mem_homologicallyTrivial_iff _ _).2
    HomologyCobordism.Cylinder.emptyClosed.2

end HomologyCylinderMonoid

namespace UnitSquare

open ThickenedOrientation

/-- The model space `E¹ × E¹` of the square has dimension 2. -/
local instance fact_finrank_squareModel :
    Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) = 2) :=
  ⟨by simp⟩

/-- **The inhabitant.** The printed unit `1_Σ = (Σ × [0,1], id)` over the square `Σ = [-1,1]²`:
a homology cobordism over a non-empty surface, every parameter closed. -/
def cobordism : HomologyCobordism (Icc (-1 : ℝ) 1 × Icc (-1 : ℝ) 1) unitSquareOrientation :=
  HomologyCobordism.unit _ unitSquareOrientation

/-- **The inhabitant.** The unit over the square as a homology cylinder. -/
def cylinder :
    HomologyCobordism.Cylinder (Icc (-1 : ℝ) 1 × Icc (-1 : ℝ) 1) unitSquareOrientation :=
  HomologyCobordism.Cylinder.unit _ unitSquareOrientation

/-- The unit over the square is not empty. -/
theorem nonempty_cobordism : Nonempty cobordism :=
  ⟨(((⟨0, by norm_num, by norm_num⟩, ⟨0, by norm_num, by norm_num⟩), 0) : ThickenedUnitSquare)⟩

/-- The unit over the square is a mapping cylinder of the identity and homologically trivial. -/
theorem cobordism_isMappingCylinder_and_trivial :
    cobordism.IsMappingCylinder (.refl _) ∧ cobordism.IsHomologicallyTrivial :=
  ⟨HomologyCobordism.isMappingCylinder_unit, HomologyCobordism.isHomologicallyTrivial_unit⟩

/-- The orientation of the thickened square `[-1,1]² × [0,1]` has an oriented cube chart: an
instance of `SkeinCube.orientedCharts_nonempty` (every orientation of a non-empty Hausdorff smooth
3-manifold has one). -/
theorem exists_mem_orientedCharts :
    ∃ β, β ∈ SkeinCube.orientedCharts unitSquareOrientation := by
  haveI : Nonempty ThickenedUnitSquare :=
    ⟨((⟨0, by norm_num, by norm_num⟩, ⟨0, by norm_num, by norm_num⟩), 0)⟩
  exact SkeinCube.orientedCharts_nonempty unitSquareOrientation

end UnitSquare

