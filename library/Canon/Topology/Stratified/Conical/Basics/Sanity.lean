/-
Tests for the category of basics.
-/
import Canon.Topology.Stratified.Conical.Basics
import Canon.Lemmas.Topology.Conical.BasicImage
import Canon.Lemmas.Topology.Conical.GlobalChart
import Canon.Lemmas.Topology.Conical.ChartFamily
import Canon.Topology.Stratified.CZero.Sanity
import Canon.Topology.Stratified.Conical.Map.Sanity
import Canon.Lemmas.Topology.Conical.EmptyLink
import Mathlib.Analysis.Calculus.Deriv.Abs

/-!
# Tests for the category of basics

* Basics with one stratum are conically smoothly, not only topologically, Euclidean; the cone-locus
  of a basic is one stratum.
* Examples: every Euclidean space, and the line stratified at a point, which is `ℝ⁰ × C(S⁰)`.
* Properties: every object is homeomorphic to some `ℝ^k × C(L)` with `L` compact and is connected;
  the morphisms are the conically smooth open embeddings; both inclusions are fully faithful with
  the basics as image.
* The space of embeddings: its vertices are morphisms; a smooth path of translations is an edge
  from the identity to the translation by one; `x ↦ x + |t|` is no edge.
* Non-examples: two points and the empty space are no basics; a constant map, the inclusion of
  a point into the line and the homeomorphism `x ↦ x³` of the line are no morphisms.
-/

noncomputable section

namespace Topology

namespace ConicalBasicsTest

open CategoryTheory Set
open scoped NNReal

/-! ### Examples -/

theorem isBasic_euclidean (n : ℕ) : (Conical.euclidean n).IsBasic := by
  obtain ⟨φ, hφ, -, -, h⟩ := Conical.exists_chart_euclidean n
  exact ⟨φ, hφ, h⟩

/-- Every Euclidean space is a basic of both categories. -/
theorem exists_object_euclidean (n : ℕ) :
    (∃ b : Bsc.1.1, Bsc.1.2.obj b = Snglr.of (Conical.euclidean n)) ∧
      letI : EnrichedCategory SSet.{0} Bsc.2.1 := Bsc.2.2.1
      ∃ b : Bsc.2.1, (Bsc.2.2.2.obj b).space = Conical.euclidean n :=
  ⟨⟨(⟨Snglr.of (Conical.euclidean n), isBasic_euclidean n⟩ : BscCat), rfl⟩,
    ⟨(⟨Conical.euclidean n, isBasic_euclidean n⟩ : BscInfty), rfl⟩⟩

/-- The line stratified at a point is `ℝ⁰ × C(S⁰)`. -/
theorem exists_object_line :
    (∃ b : Bsc.1.1, Bsc.1.2.obj b = Snglr.of (Conical.coneFiniteSet Bool)) ∧
      ∃ φ ∈ (Conical.coneFiniteSet Bool).charts,
        φ.dim = 0 ∧ φ.link.carrier = Bool ∧ range φ.map = univ :=
  let ⟨φ, hφ, _, _, h⟩ := Conical.exists_chart_coneFiniteSet Bool
  ⟨⟨(⟨Snglr.of (Conical.coneFiniteSet Bool), φ, hφ, h⟩ : BscCat), rfl⟩,
    Conical.exists_chart_coneFiniteSet Bool⟩

/-! ### Properties -/

/-- A basic is `ℝ^k × C(L)`: a compact conically smooth `L` and a stratified open embedding onto
the space. -/
theorem exists_homeomorph {X : ConicallySmoothStratifiedSpace} (h : X.IsBasic) :
    ∃ (k : ℕ) (L : ConicallySmoothStratifiedSpace)
      (e : EuclideanSpace ℝ (Fin k) × OpenCone L.carrier ≃ₜ X.carrier),
      CompactSpace L.carrier ∧
        IsStratifiedOpenEmbedding
          (StratifiedSpace.basicStrat (EuclideanSpace ℝ (Fin k)) L.toStratifiedSpace)
          X.toStratifiedSpace.strat e := by
  obtain ⟨φ, hφ, h⟩ := h
  exact ⟨φ.dim, ⟨φ.link, φ.str⟩, (X.str.isOpenEmbedding_map hφ).toIsEmbedding.toHomeomorphOfSurjective
      (range_eq_univ.1 h),
    X.str.compactSpace_link hφ, X.str.isStratifiedOpenEmbedding_map hφ⟩

/-- A basic is connected. -/
theorem connectedSpace {X : ConicallySmoothStratifiedSpace} (h : X.IsBasic) :
    ConnectedSpace X.carrier := by
  obtain ⟨φ, hφ, h⟩ := h
  have hL : ConnectedSpace (OpenCone φ.link.carrier) := by
    refine connectedSpace_iff_univ.2 ?_
    refine ⟨⟨OpenCone.apex, trivial⟩, isPreconnected_of_forall OpenCone.apex fun c _ => ?_⟩
    rcases OpenCone.eq_apex_or_eq_mk c with rfl | ⟨t, y, -, rfl⟩
    · exact ⟨{OpenCone.apex}, subset_univ _, rfl, rfl, isPreconnected_singleton⟩
    · exact ⟨range fun s : ℝ => OpenCone.mk (Real.toNNReal s) y, subset_univ _,
        ⟨0, OpenCone.mk_eq_apex_iff.2 Real.toNNReal_zero⟩, ⟨t, congrArg (OpenCone.mk · y) (Real.toNNReal_coe)⟩,
        (isConnected_range (OpenCone.continuous_mk.comp
          (continuous_real_toNNReal.prodMk continuous_const))).isPreconnected⟩
  exact connectedSpace_iff_univ.2 (h ▸ isConnected_range (X.str.isOpenEmbedding_map hφ).continuous)

/-- The points of the cone-locus of a basic make up one stratum. -/
theorem exists_locus_stratum {X : ConicallySmoothStratifiedSpace} (h : X.IsBasic) :
    ∃ (φ : BasicChart ConicallySmoothStructure X.toStratifiedSpace) (s : WithUpper X.toStratifiedSpace.poset),
      φ ∈ X.charts ∧ range φ.map = univ ∧
        ∀ z, X.toStratifiedSpace.strat (φ.map z) = s ↔ z.2 = OpenCone.apex := by
  obtain ⟨φ, hφ, h⟩ := h
  obtain ⟨-, G, hG, hinj⟩ := X.str.isStratifiedOpenEmbedding_map hφ
  refine ⟨φ, G.base (WithUpper.toUpper (⊥ : WithBot φ.link.poset)), hφ, h, fun z => ?_⟩
  have hz : X.toStratifiedSpace.strat (φ.map z) = G.base (φ.link.openConeStrat z.2) := by
    rw [← hG]
    exact G.comm z
  have := X.str.compactSpace_link hφ
  rw [hz, ← StratifiedSpace.openCone_strat_eq_bot_iff φ.link z.2]
  exact ⟨fun e => hinj ⟨z, rfl⟩ ⟨(z.1, OpenCone.apex), rfl⟩ e, fun e => congrArg G.base e⟩

/-- A basic with one stratum is conically smoothly isomorphic to a Euclidean space: its link is
empty, and the chart onto the whole space is an open embedding of the Euclidean space. -/
theorem exists_euclidean_iso {X : ConicallySmoothStratifiedSpace} (h : X.IsBasic)
    (h₁ : (range X.toStratifiedSpace.strat).Subsingleton) :
    ∃ (k : ℕ) (f : (Conical.euclidean k).carrier → X.carrier),
      IsConicallySmoothOpenEmbedding f ∧ Function.Surjective f := by
  obtain ⟨φ, s, hφ, hr, hs⟩ := exists_locus_stratum h
  have : IsEmpty φ.link.carrier := ⟨fun x => OpenCone.mk_eq_apex_iff.not.2 one_ne_zero
    ((hs (0, OpenCone.mk 1 x)).1
      ((h₁ ⟨_, rfl⟩ ⟨_, rfl⟩).trans ((hs (0, OpenCone.apex)).2 rfl)))⟩
  refine ⟨φ.dim, fun p => φ.map (p, OpenCone.apex),
    isConicallySmoothOpenEmbedding_chart hφ, fun x => ?_⟩
  obtain ⟨⟨p, c⟩, rfl⟩ := range_eq_univ.1 hr x
  exact ⟨p, congrArg (fun c => φ.map (p, c)) (Subsingleton.elim OpenCone.apex c)⟩

/-- The objects are spaces `ℝ^k × C(L)` with `L` compact. -/
theorem obj_homeomorph (b : Bsc.1.1) :
    ∃ (k : ℕ) (L : ConicallySmoothStratifiedSpace)
      (e : EuclideanSpace ℝ (Fin k) × OpenCone L.carrier ≃ₜ (Bsc.1.2.obj b).toSpace.carrier),
      CompactSpace L.carrier ∧
        IsStratifiedOpenEmbedding
          (StratifiedSpace.basicStrat (EuclideanSpace ℝ (Fin k)) L.toStratifiedSpace)
          (Bsc.1.2.obj b).toSpace.toStratifiedSpace.strat e :=
  exists_homeomorph (show BscCat from b).2

/-- The objects are connected. -/
theorem obj_connectedSpace (b : Bsc.1.1) : ConnectedSpace (Bsc.1.2.obj b).toSpace.carrier :=
  connectedSpace (show BscCat from b).2

/-- The morphisms between two basics are all the conically smooth open embeddings. -/
theorem hom_iff (a b : Bsc.1.1)
    (f : (Bsc.1.2.obj a).toSpace.carrier → (Bsc.1.2.obj b).toSpace.carrier) :
    (∃ g : a ⟶ b, (Bsc.1.2.map g).1 = f) ↔ IsConicallySmoothOpenEmbedding f := by
  refine ⟨fun ⟨g, hg⟩ => hg ▸ (Bsc.1.2.map g).2, fun h => ?_⟩
  obtain ⟨g, hg⟩ := ((ObjectProperty.fullyFaithfulι
    (fun X : Snglr => X.toSpace.IsBasic)).map_bijective a b).2 ⟨f, h⟩
  exact ⟨g, congrArg Subtype.val hg⟩

/-- Morphisms compose as functions and the identity is the identity map. -/
theorem map_comp {a b c : Bsc.1.1} (f : a ⟶ b) (g : b ⟶ c) :
    (Bsc.1.2.map (f ≫ g)).1 = (Bsc.1.2.map g).1 ∘ (Bsc.1.2.map f).1 ∧
      (Bsc.1.2.map (𝟙 a)).1 = id :=
  ⟨rfl, rfl⟩

theorem fullyFaithful : Bsc.1.2.Full ∧ Bsc.1.2.Faithful :=
  ⟨(ObjectProperty.fullyFaithfulι _).full, (ObjectProperty.fullyFaithfulι _).faithful⟩

theorem exists_obj_iff (X : Snglr) : (∃ b : Bsc.1.1, Bsc.1.2.obj b = X) ↔ X.toSpace.IsBasic :=
  ⟨fun ⟨b, hb⟩ => hb ▸ (show BscCat from b).2, fun h => ⟨(⟨X, h⟩ : BscCat), rfl⟩⟩

/-! ### The ∞-category -/

/-- The objects of the ∞-category are the basics. -/
theorem exists_obj_infty_iff (X : ConicallySmoothStratifiedSpace) :
    letI : EnrichedCategory SSet.{0} Bsc.2.1 := Bsc.2.2.1
    (∃ b : Bsc.2.1, (Bsc.2.2.2.obj b).space = X) ↔ X.IsBasic :=
  ⟨fun ⟨b, hb⟩ => hb ▸ (show BscInfty from b).2, fun h => ⟨(⟨X, h⟩ : BscInfty), rfl⟩⟩

/-- The ∞-category keeps all the spaces of morphisms between basics. -/
theorem isIso_map (a b : Bsc.2.1) :
    letI : EnrichedCategory SSet.{0} Bsc.2.1 := Bsc.2.2.1
    IsIso (Bsc.2.2.2.map a b) :=
  inferInstanceAs (IsIso (𝟙 _))

/-- A vertex of a space of morphisms is an open embedding of the spaces which keeps the order of the
strata. -/
theorem isOpenEmbedding_of_vertex (a b : Bsc.2.1)
    (f : (Bsc.2.2.1.Hom a b).obj (Opposite.op (SimplexCategory.mk 0))) :
    letI : EnrichedCategory SSet.{0} Bsc.2.1 := Bsc.2.2.1
    let g := fun x => (id f : (embeddingSpace (Bsc.2.2.2.obj a).space (Bsc.2.2.2.obj b).space).obj
      (Opposite.op (SimplexCategory.mk 0))).1 (0, x)
    IsOpenEmbedding g ∧ ∀ u v,
      ((Bsc.2.2.2.obj b).space.toStratifiedSpace.strat (g u) ≤
          (Bsc.2.2.2.obj b).space.toStratifiedSpace.strat (g v) ↔
        (Bsc.2.2.2.obj a).space.toStratifiedSpace.strat u ≤
          (Bsc.2.2.2.obj a).space.toStratifiedSpace.strat v) := by
  let : EnrichedCategory SSet.{0} Bsc.2.1 := Bsc.2.2.1
  have : Subsingleton (Fin (SimplexCategory.mk 0).len → ℝ) :=
    inferInstanceAs (Subsingleton (Fin 0 → ℝ))
  have h := (id f : (embeddingSpace (Bsc.2.2.2.obj a).space (Bsc.2.2.2.obj b).space).obj
    (Opposite.op (SimplexCategory.mk 0))).2
  exact ⟨h.isOpenEmbedding 0, IsOpenEmbeddingFamily.strat_le_iff_of_isBasic
    (show BscInfty from a).2 h 0⟩

/-- Families are composed parameter by parameter. -/
theorem comp_apply (a b c : Bsc.2.1) {n : SimplexCategoryᵒᵖ}
    (f : (Bsc.2.2.1.Hom a b).obj n) (g : (Bsc.2.2.1.Hom b c).obj n) :
    letI : EnrichedCategory SSet.{0} Bsc.2.1 := Bsc.2.2.1
    (id (((Bsc.2.2.1.comp a b c).app n).hom (f, g)) :
      (embeddingSpace (Bsc.2.2.2.obj a).space (Bsc.2.2.2.obj c).space).obj n).1 =
      fun z => (id g : (embeddingSpace (Bsc.2.2.2.obj b).space (Bsc.2.2.2.obj c).space).obj n).1
        (z.1, (id f : (embeddingSpace (Bsc.2.2.2.obj a).space (Bsc.2.2.2.obj b).space).obj n).1 z) :=
  rfl

/-- The edge of translations of the line from the identity to the translation by one. -/
abbrev translations (z : (Fin (SimplexCategory.mk 1).len → ℝ) × EuclideanSpace ℝ (Fin 1)) :
    EuclideanSpace ℝ (Fin 1) :=
  z.2 + (∑ i, z.1 i) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)

theorem isOpenEmbeddingFamily_translations :
    IsOpenEmbeddingFamily (X := Conical.euclidean 1) (Y := Conical.euclidean 1)
      (Fin (SimplexCategory.mk 1).len → ℝ) translations := by
  have hsum : ContDiff ℝ (⊤ : ℕ∞) fun t : Fin (SimplexCategory.mk 1).len → ℝ =>
      (∑ i, t i) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) :=
    (ContDiff.sum fun i _ => contDiff_apply ℝ ℝ i).smul contDiff_const
  let e : (Fin (SimplexCategory.mk 1).len → ℝ) × EuclideanSpace ℝ (Fin 1) ≃ₜ
      (Fin (SimplexCategory.mk 1).len → ℝ) × EuclideanSpace ℝ (Fin 1) :=
    { toFun := fun z => (z.1, translations z)
      invFun := fun z => (z.1, z.2 - (∑ i, z.1 i) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ))
      left_inv := fun z => Prod.ext rfl (add_sub_cancel_right _ _)
      right_inv := fun z => Prod.ext rfl (sub_add_cancel _ _)
      continuous_toFun := continuous_fst.prodMk (continuous_snd.add (hsum.continuous.comp continuous_fst))
      continuous_invFun := continuous_fst.prodMk
        (continuous_snd.sub (hsum.continuous.comp continuous_fst)) }
  refine Supplements.isOpenEmbeddingFamily_iff.2
    ⟨e.isOpenEmbedding, fun _ _ _ => Iff.rfl,
      Conical.isConicallySmoothFamilyOn_euclidean isOpen_univ
        (contDiff_snd.add (hsum.comp contDiff_fst)).contDiffOn, fun k hk => ?_⟩
  refine (Conical.isConicallySmoothFamilyOn_euclidean e.isOpenEmbedding.isOpen_range
    (contDiff_snd.sub (hsum.comp contDiff_fst)).contDiffOn).congr ?_
  rintro _ ⟨z, rfl⟩
  exact (hk z).trans
    (add_sub_cancel_right z.2 ((∑ i, z.1 i) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ))).symm

/-- An edge of the space of morphisms from the line to itself: it runs from the identity to the
translation by one, in this order. -/
theorem exists_path (h : (Conical.euclidean 1).IsBasic) :
    ∃ f : (Bsc.2.2.1.Hom (⟨Conical.euclidean 1, h⟩ : BscInfty) (⟨Conical.euclidean 1, h⟩ : BscInfty)).obj
        (Opposite.op (SimplexCategory.mk 1)), ∀ x : EuclideanSpace ℝ (Fin 1),
      (((embeddingSpace (Conical.euclidean 1) (Conical.euclidean 1)).map
        (SimplexCategory.const (SimplexCategory.mk 0) (SimplexCategory.mk 1) 0).op).hom (id f)).1
          (0, x) = x ∧
      (((embeddingSpace (Conical.euclidean 1) (Conical.euclidean 1)).map
        (SimplexCategory.const (SimplexCategory.mk 0) (SimplexCategory.mk 1) 1).op).hom (id f)).1
          (0, x) = x + EuclideanSpace.single (0 : Fin 1) (1 : ℝ) := by
  refine ⟨⟨translations, isOpenEmbeddingFamily_translations⟩, fun x => ⟨?_, ?_⟩⟩
  · show translations (simplexMap (p := 1) (q := 0) (fun _ => 0) 0, x) = x
    simp [translations, simplexMap, (Fin.succ_ne_zero _).symm]
  · show translations (simplexMap (p := 1) (q := 0) (fun _ => 1) 0, x) = _
    simp [translations, simplexMap, barycentric, Subsingleton.elim _ (0 : Fin 1)]

/-- Of the edge of translations the vertex `0` is the identity and the vertex `1` the translation
by one. -/
theorem edge_vertices :
    ∀ f : (embeddingSpace (Conical.euclidean 1) (Conical.euclidean 1)).obj
      (Opposite.op (SimplexCategory.mk 1)), f.1 = translations → ∀ x : EuclideanSpace ℝ (Fin 1),
      (((embeddingSpace (Conical.euclidean 1) (Conical.euclidean 1)).map
        (SimplexCategory.const (SimplexCategory.mk 0) (SimplexCategory.mk 1) 0).op).hom f).1
          (0, x) = x ∧
      (((embeddingSpace (Conical.euclidean 1) (Conical.euclidean 1)).map
        (SimplexCategory.const (SimplexCategory.mk 0) (SimplexCategory.mk 1) 1).op).hom f).1
          (0, x) = x + EuclideanSpace.single (0 : Fin 1) (1 : ℝ) := by
  intro f hf x
  constructor
  · show f.1 (simplexMap (p := 1) (q := 0) (fun _ => 0) 0, x) = x
    rw [hf]
    simp [translations, simplexMap, (Fin.succ_ne_zero _).symm]
    rfl
  · show f.1 (simplexMap (p := 1) (q := 0) (fun _ => 1) 0, x) = _
    rw [hf]
    simp [translations, simplexMap, barycentric, Subsingleton.elim _ (0 : Fin 1)]
    rfl

/-- The path of translations `x ↦ x + |t|` is continuous and consists of morphisms, and is no
edge: it is not smooth in the parameter. -/
theorem not_path_abs (h : (Conical.euclidean 1).IsBasic) :
    ¬ ∃ f : (Bsc.2.2.1.Hom (⟨Conical.euclidean 1, h⟩ : BscInfty) (⟨Conical.euclidean 1, h⟩ : BscInfty)).obj
        (Opposite.op (SimplexCategory.mk 1)),
      (id f : (embeddingSpace (Conical.euclidean 1) (Conical.euclidean 1)).obj
        (Opposite.op (SimplexCategory.mk 1))).1 = fun z : (Fin 1 → ℝ) × EuclideanSpace ℝ (Fin 1) =>
        z.2 + |z.1 0| • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) := by
  rintro ⟨f', hf⟩
  let f : (embeddingSpace (Conical.euclidean 1) (Conical.euclidean 1)).obj
    (Opposite.op (SimplexCategory.mk 1)) := f'
  replace hf : f.1 = _ := hf
  let τ : BasicChart ConicallySmoothStructure (Conical.euclidean 1).toStratifiedSpace :=
    ⟨1, StratifiedSpace.empty, ConicalLevel.toStructure 1 Conical.emptyLink₁, fun z => z.1⟩
  have hτ : τ ∈ (Conical.euclidean 1).charts := Conical.identityChart_mem_euclidean 1
  have : IsEmpty τ.link.carrier := inferInstanceAs (IsEmpty PEmpty)
  have hs := f.2.2.2.1 τ hτ τ hτ (fun z => (f.1 (τ.prodMap _ z), OpenCone.apex)) fun z _ => rfl
  have hU : τ.prodMap (Fin (SimplexCategory.mk 1).len → ℝ) ⁻¹' (univ ∩ f.1 ⁻¹' range τ.map) = univ :=
    eq_univ_of_forall fun z => ⟨mem_univ _, (f.1 (τ.prodMap _ z), OpenCone.apex), rfl⟩
  have hs' := contDiffOn_of_smoothOn isOpen_univ (hU ▸ hs)
  have hd : ContDiff ℝ (⊤ : ℕ∞) fun t : ℝ =>
      (EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ)
        (f.1 (τ.prodMap _ (((fun _ => t), 0), OpenCone.apex))) := by
    refine (EuclideanSpace.proj (0 : Fin 1) :
      EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).contDiff.comp ?_
    exact (contDiffOn_univ.1 hs').comp
      ((contDiff_pi.2 fun _ => contDiff_id).prodMk contDiff_const)
  refine not_differentiableAt_abs_zero
    (((hd.differentiable (by simp)).differentiableAt (x := (0 : ℝ))).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun t => ?_))
  rw [hf]
  simp [BasicChart.prodMap, τ]

/-- The cone on a finite set is a basic, such as the line stratified at a point. -/
theorem isBasic_coneFiniteSet (K : Type) [TopologicalSpace K] [DiscreteTopology K] [Finite K] :
    (Conical.coneFiniteSet K).IsBasic :=
  let ⟨φ, hφ, _, _, h⟩ := Conical.exists_chart_coneFiniteSet K
  ⟨φ, hφ, h⟩

/-- There is no morphism from the point to the line, as it would not be open. -/
theorem not_hom_point_line :
    ¬ ∃ a b : Bsc.1.1, Bsc.1.2.obj a = Snglr.of (Conical.finiteSet PUnit.{1}) ∧
      Bsc.1.2.obj b = Snglr.of (Conical.euclidean 1) ∧ Nonempty (Bsc.1.2.obj a ⟶ Bsc.1.2.obj b) := by
  rintro ⟨a, b, ha, hb, ⟨g⟩⟩
  let g' : Snglr.of (Conical.finiteSet PUnit.{1}) ⟶ Snglr.of (Conical.euclidean 1) :=
    eqToHom ha.symm ≫ g ≫ eqToHom hb
  let f : PUnit.{1} → EuclideanSpace ℝ (Fin 1) := g'.1
  have h : IsOpen (f '' univ) := g'.2.2 univ isOpen_univ
  have h' : f '' univ = {f PUnit.unit} := by rw [univ_unique, image_singleton]
  rw [h'] at h
  exact not_isOpen_singleton (f PUnit.unit) h

/-- There is no morphism from the line to the point, as it would not be injective. -/
theorem not_hom_line_point :
    ¬ ∃ a b : Bsc.1.1, Bsc.1.2.obj a = Snglr.of (Conical.euclidean 1) ∧
      Bsc.1.2.obj b = Snglr.of (Conical.euclidean 0) ∧ Nonempty (Bsc.1.2.obj a ⟶ Bsc.1.2.obj b) := by
  rintro ⟨a, b, ha, hb, ⟨g⟩⟩
  let g' : Snglr.of (Conical.euclidean 1) ⟶ Snglr.of (Conical.euclidean 0) :=
    eqToHom ha.symm ≫ g ≫ eqToHom hb
  let f : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 0) := g'.1
  have hf : Function.Injective f := g'.2.1.2.1.injective
  have := hf (a₁ := 0) (a₂ := EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) (Subsingleton.elim _ _)
  simpa using congrArg (fun p : EuclideanSpace ℝ (Fin 1) => p 0) this

/-- The space of morphisms of the ∞-category from the line to the point is empty. -/
theorem isEmpty_hom_infty (h : (Conical.euclidean 1).IsBasic) (h' : (Conical.euclidean 0).IsBasic)
    (n : SimplexCategoryᵒᵖ) :
    IsEmpty ((Bsc.2.2.1.Hom (⟨Conical.euclidean 1, h⟩ : BscInfty)
      (⟨Conical.euclidean 0, h'⟩ : BscInfty)).obj n) := by
  refine ⟨fun f => ?_⟩
  have hf := (id f :
    (embeddingSpace (Conical.euclidean 1) (Conical.euclidean 0)).obj n).2.1.injective
  have := @hf (0, (0 : EuclideanSpace ℝ (Fin 1))) (0, EuclideanSpace.single (0 : Fin 1) (1 : ℝ))
    (Prod.ext rfl (Subsingleton.elim (α := EuclideanSpace ℝ (Fin 0)) _ _))
  simpa using congrArg (fun p : _ × EuclideanSpace ℝ (Fin 1) => p.2 0) this

/-- Being a homeomorphism of basics that keeps the strata is not enough for a morphism: `x ↦ x³`
of the line, whose inverse is not smooth, is none. -/
theorem not_hom_cube :
    ¬ ∃ (a b : Bsc.1.1) (ha : Bsc.1.2.obj a = Snglr.of (Conical.euclidean 1))
      (hb : Bsc.1.2.obj b = Snglr.of (Conical.euclidean 1)) (g : a ⟶ b),
      (eqToHom ha.symm ≫ Bsc.1.2.map g ≫ eqToHom hb).1 =
        fun p : EuclideanSpace ℝ (Fin 1) => (p 0) ^ 2 • p :=
  fun ⟨_, _, ha, hb, g, hg⟩ => ConicalMapTest.not_embedding_cube
    (show IsConicallySmoothEmbedding (X := Conical.euclidean 1) (Y := Conical.euclidean 1)
      (fun p : EuclideanSpace ℝ (Fin 1) => (p 0) ^ 2 • p) from
      hg ▸ (eqToHom ha.symm ≫ Bsc.1.2.map g ≫ eqToHom hb).2.1)

/-- Nor is it a vertex of the space of morphisms of the ∞-category. -/
theorem not_vertex_cube (h : (Conical.euclidean 1).IsBasic) :
    ¬ ∃ f : (Bsc.2.2.1.Hom (⟨Conical.euclidean 1, h⟩ : BscInfty)
        (⟨Conical.euclidean 1, h⟩ : BscInfty)).obj (Opposite.op (SimplexCategory.mk 0)),
      (fun x => (id f : (embeddingSpace (Conical.euclidean 1) (Conical.euclidean 1)).obj
        (Opposite.op (SimplexCategory.mk 0))).1 (0, x)) =
          fun p : EuclideanSpace ℝ (Fin 1) => (p 0) ^ 2 • p := by
  rintro ⟨f, hf⟩
  exact ConicalMapTest.not_embedding_cube
    (show IsConicallySmoothEmbedding (X := Conical.euclidean 1) (Y := Conical.euclidean 1)
      (fun p : EuclideanSpace ℝ (Fin 1) => (p 0) ^ 2 • p) from
      hf ▸ ((id f : (embeddingSpace (Conical.euclidean 1) (Conical.euclidean 1)).obj
        (Opposite.op (SimplexCategory.mk 0))).2.isConicallySmoothOpenEmbedding
          (E := Fin 0 → ℝ)
          ⟨⟨_, ((id f : (embeddingSpace (Conical.euclidean 1) (Conical.euclidean 1)).obj
              (Opposite.op (SimplexCategory.mk 0))).2.isOpenEmbedding (E := Fin 0 → ℝ) 0).continuous⟩,
            ContinuousMap.id _, fun _ => rfl⟩ (fun _ => rfl) fun _ _ _ => le_rfl).1)

/-! ### Non-examples -/

theorem not_isBasic_empty : ¬ Conical.emptySpace.IsBasic := fun h =>
  have := (connectedSpace h).toNonempty
  this.elim fun x : PEmpty => x.elim

theorem not_isBasic_twoPoints : ¬ (Conical.finiteSet Bool).IsBasic := fun h => by
  have : ConnectedSpace Bool := connectedSpace h
  exact Bool.false_ne_true (PreconnectedSpace.constant inferInstance (f := (id : Bool → Bool))
    continuous_id)

/-- Two points are no object of the category of basics. -/
theorem not_obj_twoPoints :
    ¬ ∃ b : Bsc.1.1, Bsc.1.2.obj b = Snglr.of (Conical.finiteSet Bool) := fun h =>
  not_isBasic_twoPoints ((exists_obj_iff _).1 h)

/-- Two points are no object of the ∞-category of basics. -/
theorem not_obj_infty_twoPoints :
    letI : EnrichedCategory SSet.{0} Bsc.2.1 := Bsc.2.2.1
    ¬ ∃ b : Bsc.2.1, (Bsc.2.2.2.obj b).space = Conical.finiteSet Bool := fun h =>
  not_isBasic_twoPoints ((exists_obj_infty_iff _).1 h)

/-- The empty space is no object of either category. -/
theorem not_obj_empty :
    (¬ ∃ b : Bsc.1.1, Bsc.1.2.obj b = Snglr.of Conical.emptySpace) ∧
      letI : EnrichedCategory SSet.{0} Bsc.2.1 := Bsc.2.2.1
      ¬ ∃ b : Bsc.2.1, (Bsc.2.2.2.obj b).space = Conical.emptySpace :=
  ⟨fun h => not_isBasic_empty ((exists_obj_iff _).1 h),
    fun h => not_isBasic_empty ((exists_obj_infty_iff _).1 h)⟩

/-- A morphism identifies no two points, so the constant maps of the line are none. -/
theorem map_injective :
    ¬ ∃ (a b : Bsc.1.1) (g : a ⟶ b) (x y : (Bsc.1.2.obj a).toSpace.carrier),
      x ≠ y ∧ (Bsc.1.2.map g).1 x = (Bsc.1.2.map g).1 y := by
  rintro ⟨a, b, g, x, y, hxy, h⟩
  exact hxy ((Bsc.1.2.map g).2.1.2.1.injective h)

/-- A morphism is open, so the inclusion of a point into the line is none. -/
theorem map_isOpenMap :
    ¬ ∃ (a b : Bsc.1.1) (g : a ⟶ b), ¬ IsOpenMap (Bsc.1.2.map g).1 := by
  rintro ⟨a, b, g, h⟩
  exact h (Bsc.1.2.map g).2.2

end ConicalBasicsTest

end Topology

end
