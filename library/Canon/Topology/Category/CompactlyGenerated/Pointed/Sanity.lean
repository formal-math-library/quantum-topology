import Canon.Topology.Category.CompactlyGenerated.Pointed
import Mathlib.Topology.Compactification.OnePoint.Basic
import Mathlib.Topology.Compactification.StoneCech
import Mathlib.Topology.Convenient.HomSpace
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Topology.Instances.RatLemmas

universe u v w

open CategoryTheory Topology TopologicalSpace

namespace CGWHTop.Sanity

theorem isCompactlyClosed_of_isClosed {X : Type v} [TopologicalSpace X] {s : Set X}
    (hs : IsClosed s) : IsCompactlyClosed.{u} s :=
  fun _ g => hs.preimage g.continuous

theorem isCompactlyClosed_iff_isClosed_of_compact_t2 (X : Type u) [TopologicalSpace X]
    [CompactSpace X] [T2Space X] (s : Set X) : IsCompactlyClosed.{u} s ↔ IsClosed s :=
  ⟨fun h => by simpa using h (CompHaus.of X) (ContinuousMap.id X), isCompactlyClosed_of_isClosed⟩

theorem uCompactlyGeneratedSpace_iff_isCompactlyClosed (X : Type v) [TopologicalSpace X] :
    UCompactlyGeneratedSpace.{u} X ↔ ∀ s : Set X, IsCompactlyClosed.{u} s → IsClosed s := by
  constructor
  · intro _ s hs
    exact UCompactlyGeneratedSpace.isClosed hs
  · intro h
    exact uCompactlyGeneratedSpace_of_isClosed h

theorem uCompactlyGeneratedSpace_of_compact_t2 (X : Type u) [TopologicalSpace X]
    [CompactSpace X] [T2Space X] : UCompactlyGeneratedSpace.{u} X :=
  uCompactlyGeneratedSpace_of_isClosed fun _ hs => by
    simpa using hs (CompHaus.of X) (ContinuousMap.id X)

theorem weakHausdorffSpace_of_t2 (X : Type v) [TopologicalSpace X] [T2Space X] :
    WeakHausdorffSpace.{u} X :=
  ⟨fun _ g => (isCompact_range g.continuous).isClosed⟩

def evenCode (x : OnePoint ℕ) : CofiniteTopology ℕ :=
  CofiniteTopology.of (x.elim 0 fun n => 2 * n + 2)

theorem evenCode_injective : Function.Injective evenCode := by
  intro x y h
  have h' := CofiniteTopology.of.injective h
  induction x using OnePoint.rec <;> induction y using OnePoint.rec <;>
    simp only [OnePoint.elim_infty, OnePoint.elim_some] at h'
  · rfl
  · omega
  · omega
  · exact congrArg _ (by omega)

theorem continuous_evenCode : Continuous evenCode := by
  refine continuous_iff_isClosed.2 fun s hs => ?_
  rcases CofiniteTopology.isClosed_iff.1 hs with rfl | hfin
  · simp
  · exact (hfin.preimage evenCode_injective.injOn).isClosed

theorem t1Space_and_not_weakHausdorffSpace_cofinite :
    T1Space (CofiniteTopology ℕ) ∧ ¬ WeakHausdorffSpace.{0} (CofiniteTopology ℕ) := by
  refine ⟨inferInstance, fun h => ?_⟩
  have hc := h.isClosed_range (CompHaus.of (OnePoint ℕ))
    (⟨evenCode, continuous_evenCode⟩ : C(OnePoint ℕ, CofiniteTopology ℕ))
  rcases CofiniteTopology.isClosed_iff.1 hc with hu | hfin
  · obtain ⟨x, hx⟩ : CofiniteTopology.of 1 ∈ Set.range evenCode := by
      change _ ∈ Set.range (⟨evenCode, continuous_evenCode⟩ : C(OnePoint ℕ, CofiniteTopology ℕ))
      rw [hu]
      exact Set.mem_univ _
    have hx' := CofiniteTopology.of.injective hx
    induction x using OnePoint.rec <;>
      simp only [OnePoint.elim_infty, OnePoint.elim_some] at hx' <;> omega
  · exact Set.infinite_range_of_injective evenCode_injective hfin

theorem isEmpty_homeomorph_cofinite (X : PointedCGWHTop.{0, 0}) :
    IsEmpty (X.right.obj ≃ₜ CofiniteTopology ℕ) := by
  refine ⟨fun e => t1Space_and_not_weakHausdorffSpace_cofinite.2 ⟨fun K g => ?_⟩⟩
  have hX : WeakHausdorffSpace.{0} X.right.obj := X.right.property
  have hc := e.isClosed_image.2 (hX.isClosed_range K ((e.symm : C(_, _)).comp g))
  have hr : e '' Set.range ((e.symm : C(_, _)).comp g) = Set.range g := by
    ext y
    simp
  rwa [hr] at hc

theorem exists_pointedCGWHTop_of_compact_t2 (K : Type u) [TopologicalSpace K] [CompactSpace K]
    [T2Space K] (k : K) :
    ∃ (X : PointedCGWHTop.{u, u}) (e : X.right.obj ≃ₜ K), e (X.hom.hom PUnit.unit) = k := by
  have := uCompactlyGeneratedSpace_of_compact_t2 K
  exact ⟨Under.mk (ObjectProperty.homMk
    (Y := ⟨CompactlyGenerated.of K, weakHausdorffSpace_of_t2 K⟩)
    (ConcreteCategory.ofHom (ContinuousMap.const _ k))), Homeomorph.refl K, rfl⟩

theorem nonempty_of_pointedCGWHTop (X : PointedCGWHTop.{u, w}) : Nonempty X.right.obj :=
  ⟨X.hom.hom PUnit.unit⟩

theorem compHausOpen_eq_compactOpen (X : Type u) (Y : Type w) [TopologicalSpace X]
    [CompactSpace X] [T2Space X] [TopologicalSpace Y] :
    ContinuousMap.compHausOpen.{u} X Y = ContinuousMap.compactOpen := by
  apply le_antisymm
  · refine iInf₂_le_of_le (CompHaus.of X) (ContinuousMap.id X) (le_of_eq ?_)
    have hid : (fun φ : C(X, Y) => φ.comp (ContinuousMap.id X)) = id :=
      funext fun φ => φ.comp_id
    rw [hid, induced_id]
  · exact le_iInf₂ fun K f => continuous_iff_le_induced.1 (ContinuousMap.continuous_precomp f)

theorem mappingSpace_of_compact_t2 (X Y : Type u) [TopologicalSpace X] [CompactSpace X]
    [T2Space X] [TopologicalSpace Y] :
    TopCat.mappingSpace.{u, u} (TopCat.of X) (TopCat.of Y) =
      TopCat.toCompactlyGenerated.{u, u}.obj (TopCat.of C(X, Y)) := by
  change TopCat.toCompactlyGenerated.{u, u}.obj
    (@TopCat.of C(X, Y) (ContinuousMap.compHausOpen.{u} X Y)) = _
  rw [compHausOpen_eq_compactOpen]

theorem continuous_eval_mappingSpace (X Y : TopCat.{w}) (x : X) :
    Continuous (fun φ : TopCat.mappingSpace.{u, w} X Y => (show C(X, Y) from φ) x) := by
  let : TopologicalSpace C(X, Y) := ContinuousMap.compHausOpen.{u} X Y
  let f : C(CompHaus.of PUnit.{u + 1}, X) := ContinuousMap.const _ x
  have hpre : Continuous[ContinuousMap.compHausOpen.{u} X Y, ContinuousMap.compactOpen]
      (fun φ : C(X, Y) => φ.comp f) :=
    continuous_iInf_dom (i := CompHaus.of PUnit.{u + 1}) (continuous_iInf_dom (i := f)
      continuous_induced_dom)
  have hev : Continuous (fun φ : C(X, Y) => φ x) :=
    (continuous_eval_const PUnit.unit).comp hpre
  exact continuous_from_compactlyGenerated (fun φ : C(X, Y) => φ x) fun _ g => hev.comp g.continuous

theorem compHausOpen_eq_induced_continuousMapGeneratedBy (X : Type v) (Y : Type w)
    [TopologicalSpace X] [TopologicalSpace Y] :
    ContinuousMap.compHausOpen.{u} X Y =
      .induced (fun φ : C(X, Y) => (⟨φ, φ.continuous.continuousGeneratedBy⟩ :
        ContinuousMapGeneratedBy (fun K : CompHaus.{u} => (K : Type u)) X Y)) inferInstance := by
  change _ = TopologicalSpace.induced _ (⨅ (K : CompHaus.{u}) (f : C(K, X)),
    .induced (ContinuousMapGeneratedBy.precomp (X := fun K : CompHaus.{u} => (K : Type u))
      (T := Y) f) ContinuousMap.compactOpen)
  simp only [ContinuousMap.compHausOpen, induced_iInf, induced_compose]
  rfl

theorem exists_homeomorph_compHausOpen_continuousMapGeneratedBy (X : Type v) (Y : Type w)
    [TopologicalSpace X] [UCompactlyGeneratedSpace.{u} X] [TopologicalSpace Y] :
    ∃ e : @Homeomorph C(X, Y) (ContinuousMapGeneratedBy (fun K : CompHaus.{u} => (K : Type u)) X Y)
      (ContinuousMap.compHausOpen.{u} X Y) _, ∀ φ : C(X, Y), ⇑(e φ) = ⇑φ := by
  let : TopologicalSpace C(X, Y) := ContinuousMap.compHausOpen.{u} X Y
  let e : C(X, Y) ≃ ContinuousMapGeneratedBy (fun K : CompHaus.{u} => (K : Type u)) X Y :=
    { toFun φ := ⟨φ, φ.continuous.continuousGeneratedBy⟩
      invFun g := ⟨g, continuous_from_uCompactlyGeneratedSpace g fun _ f => g.prop f⟩
      left_inv _ := rfl
      right_inv _ := rfl }
  exact ⟨e.toHomeomorphOfIsInducing ⟨compHausOpen_eq_induced_continuousMapGeneratedBy X Y⟩,
    fun _ => rfl⟩

theorem continuous_compactlyGenerated_of_continuous {X : Type v} {Y : Type w} [TopologicalSpace X]
    [UCompactlyGeneratedSpace.{u} X] (tY : TopologicalSpace Y) {f : X → Y}
    (hf : Continuous[_, tY] f) : Continuous[_, compactlyGenerated.{u} Y] f := by
  refine @continuous_from_uCompactlyGeneratedSpace X Y _ (compactlyGenerated.{u} Y) _ f
    fun S g => ?_
  have hF : Continuous[_, compactlyGenerated.{u} Y]
      (fun x : (Σ i : (S : CompHaus.{u}) × C(S, Y), i.1) => x.1.2 x.2) :=
    continuous_coinduced_rng
  let i : (S : CompHaus.{u}) × C(S, Y) := ⟨S, ⟨f ∘ g, hf.comp g.continuous⟩⟩
  exact @Continuous.comp _ _ _ _ _ (compactlyGenerated.{u} Y) (Sigma.mk i) _ hF
    (continuous_sigmaMk (σ := fun i : (S : CompHaus.{u}) × C(S, Y) => (i.1 : Type u)))

/-- The topology on `C(X, Y)` is the one generated by the sets
`S(U, f) = {φ | φ (f K) ⊆ U}`, for `f : K → X` with `K` compact Hausdorff and `U ⊆ Y` open. -/
theorem compHausOpen_eq_generateFrom (X : Type v) (Y : Type w) [TopologicalSpace X]
    [TopologicalSpace Y] :
    ContinuousMap.compHausOpen.{u} X Y = generateFrom
      {s | ∃ (K : CompHaus.{u}) (f : C(K, X)) (U : Set Y), IsOpen U ∧
        s = {φ : C(X, Y) | φ '' Set.range f ⊆ U}} := by
  apply le_antisymm
  · refine le_generateFrom ?_
    rintro _ ⟨K, f, U, hU, rfl⟩
    have hpre : Continuous[ContinuousMap.compHausOpen.{u} X Y, ContinuousMap.compactOpen]
        (fun φ : C(X, Y) => φ.comp f) :=
      continuous_iInf_dom (i := K) (continuous_iInf_dom (i := f) continuous_induced_dom)
    have h := @IsOpen.preimage _ _ (ContinuousMap.compHausOpen.{u} X Y) _ _ hpre _
      (ContinuousMap.isOpen_setOfPred_mapsTo (isCompact_univ (X := K)) hU)
    convert h using 1
    ext φ
    simp [Set.MapsTo, Set.subset_def]
  · refine le_iInf₂ fun K f => ?_
    rw [ContinuousMap.compactOpen_eq, induced_generateFrom_eq]
    refine generateFrom_anti ?_
    rintro _ ⟨_, ⟨C, hC, U, hU, rfl⟩, rfl⟩
    have := isCompact_iff_compactSpace.1 hC
    refine ⟨CompHaus.of C, f.comp ⟨Subtype.val, continuous_subtype_val⟩, U, hU, ?_⟩
    ext φ
    simp [Set.MapsTo, Set.subset_def]

/-- The sets `S(U, f)` are open in `map(X, Y)`, whose topology refines that of `C(X, Y)`. -/
theorem isOpen_setOf_image_subset_mappingSpace (X Y : TopCat.{w}) (K : CompHaus.{u}) (f : C(K, X))
    {U : Set Y} (hU : IsOpen U) :
    IsOpen {φ : TopCat.mappingSpace.{u, w} X Y | (show C(X, Y) from φ) '' Set.range f ⊆ U} := by
  have hid : Continuous[@compactlyGenerated.{u} C(X, Y) (ContinuousMap.compHausOpen.{u} X Y),
      ContinuousMap.compHausOpen.{u} X Y] (id : C(X, Y) → C(X, Y)) :=
    @continuous_from_compactlyGenerated _ _ (ContinuousMap.compHausOpen.{u} X Y)
      (ContinuousMap.compHausOpen.{u} X Y) id fun S g =>
        @ContinuousMap.continuous S C(X, Y) _ (ContinuousMap.compHausOpen.{u} X Y) g
  have hS : IsOpen[ContinuousMap.compHausOpen.{u} X Y] {φ : C(X, Y) | φ '' Set.range f ⊆ U} := by
    rw [compHausOpen_eq_generateFrom]
    exact isOpen_generateFrom_of_mem ⟨K, f, U, hU, rfl⟩
  exact @IsOpen.preimage _ _ (@compactlyGenerated.{u} C(X, Y) (ContinuousMap.compHausOpen.{u} X Y))
    (ContinuousMap.compHausOpen.{u} X Y) _ hid _ hS

/-- The exponential law: for compact Hausdorff spaces `K` and `X`, a map `g : K → map(X, Y)` is
continuous exactly when `(k, x) ↦ g k x` is continuous on `K × X`. -/
theorem continuous_mappingSpace_iff_continuous_uncurry (K X Y : Type u) [TopologicalSpace K]
    [CompactSpace K] [T2Space K] [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [TopologicalSpace Y] (g : K → TopCat.mappingSpace.{u, u} (TopCat.of X) (TopCat.of Y)) :
    Continuous g ↔ Continuous fun p : K × X => (show C(X, Y) from g p.1) p.2 := by
  have := uCompactlyGeneratedSpace_of_compact_t2 K
  let g' : K → C(X, Y) := g
  change Continuous[_, @compactlyGenerated.{u} C(X, Y) (ContinuousMap.compHausOpen.{u} X Y)] g' ↔
    Continuous fun p : K × X => g' p.1 p.2
  rw [compHausOpen_eq_compactOpen]
  have hid : Continuous[compactlyGenerated.{u} C(X, Y), ContinuousMap.compactOpen]
      (id : C(X, Y) → C(X, Y)) :=
    continuous_from_compactlyGenerated id fun _ f => f.continuous
  constructor
  · intro hg
    have hg' : Continuous g' :=
      @Continuous.comp K C(X, Y) C(X, Y) _ (compactlyGenerated.{u} C(X, Y))
        ContinuousMap.compactOpen g' id hid hg
    exact ContinuousMap.continuous_uncurry_of_continuous ⟨g', hg'⟩
  · intro hg
    exact continuous_compactlyGenerated_of_continuous _
      (ContinuousMap.continuous_of_continuous_uncurry g' hg)

def sphereZero : PointedCGWHTop.{u, u} :=
  Under.mk (ObjectProperty.homMk
    (Y := ⟨CompactlyGenerated.of.{u} (ULift.{u} Bool), weakHausdorffSpace_of_t2 _⟩)
    (ConcreteCategory.ofHom (ContinuousMap.const _ (ULift.up false))))

theorem exists_homeomorph_mappingSpace_sphereZero (Z : PointedCGWHTop.{u, u}) :
    ∃ e : (PointedCGWHTop.mappingSpace.{u, u} sphereZero Z).right ≃ₜ Z.right.obj,
      e ((PointedCGWHTop.mappingSpace.{u, u} sphereZero Z).hom PUnit.unit) =
        Z.hom.hom PUnit.unit := by
  let S : TopCat.{u} := TopCat.of (ULift.{u} Bool)
  let Y : TopCat.{u} := Z.right.obj.toTop
  let z₀ : Y := Z.hom.hom PUnit.unit
  let s : Y → C(S, Y) := fun z =>
    ⟨fun b => bif b.down then z else z₀, continuous_of_discreteTopology⟩
  have hs : Continuous[_, ContinuousMap.compHausOpen.{u} S Y] s := by
    rw [compHausOpen_eq_compactOpen S Y]
    refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
    refine continuous_prod_of_discrete_right.2 fun b => ?_
    rcases b with ⟨_ | _⟩
    · exact continuous_const
    · exact continuous_id
  have hs' : Continuous (Y := TopCat.mappingSpace.{u, u} S Y) s :=
    continuous_compactlyGenerated_of_continuous _ hs
  let P := {φ : TopCat.mappingSpace.{u, u} S Y // (show C(S, Y) from φ) (ULift.up false) = z₀}
  let F : P → Y := fun φ => (show C(S, Y) from φ.1) (ULift.up true)
  let G : Y → P := fun z => ⟨s z, rfl⟩
  have hGF : ∀ φ : P, G (F φ) = φ := by
    intro φ
    apply Subtype.ext
    apply ContinuousMap.ext
    rintro ⟨_ | _⟩
    · exact φ.2.symm
    · rfl
  have hF : Continuous[compactlyGenerated.{u} P, _] F :=
    continuous_from_compactlyGenerated F fun _ g =>
      ((continuous_eval_mappingSpace.{u, u} S Y (ULift.up true)).comp continuous_subtype_val).comp
        g.continuous
  have hG : Continuous[_, compactlyGenerated.{u} P] G :=
    continuous_compactlyGenerated_of_continuous _ (hs'.subtype_mk _)
  exact ⟨⟨⟨F, G, hGF, fun _ => rfl⟩, hF, hG⟩, rfl⟩

theorem isClosedEmbedding_subtypeVal_of_isClosed {X : Type v} [TopologicalSpace X] {s : Set X}
    (hs : IsClosed s) : IsClosedEmbedding (Subtype.val : s → X) :=
  hs.isClosedEmbedding_subtypeVal

end CGWHTop.Sanity

open CategoryTheory Topology Filter OnePoint

namespace CGWHTop.Sanity

theorem isClosed_of_finite_of_weakHausdorffSpace {X : Type*} [TopologicalSpace X]
    (hX : WeakHausdorffSpace.{u} X) (s : Set X) (hs : s.Finite) : IsClosed s := by
  have hpt : ∀ z : X, IsClosed ({z} : Set X) := fun z => by
    have h := hX.isClosed_range (CompHaus.of PUnit.{u + 1}) (ContinuousMap.const _ z)
    have hr : Set.range (ContinuousMap.const (CompHaus.of PUnit.{u + 1}) z) = {z} :=
      Set.ext fun _ => ⟨fun ⟨_, h⟩ => h.symm, fun h => ⟨PUnit.unit, h.symm⟩⟩
    rwa [hr] at h
  rw [← Set.biUnion_of_singleton s]
  exact hs.isClosed_biUnion fun z _ => hpt z

theorem isClosed_image_compl_of_weakHausdorffSpace {X : Type*} [TopologicalSpace X]
    (hX : WeakHausdorffSpace.{u} X) (K : CompHaus.{u}) (g : C(K, X)) {U : Set K}
    (hU : IsOpen U) : IsClosed (g '' Uᶜ) := by
  have : CompactSpace (Uᶜ : Set K) := isCompact_iff_compactSpace.1 hU.isClosed_compl.isCompact
  have h := hX.isClosed_range (CompHaus.of (Uᶜ : Set K)) (g.comp ⟨Subtype.val, by fun_prop⟩)
  change IsClosed (Set.range (g ∘ (Subtype.val : (Uᶜ : Set K) → K))) at h
  rwa [Set.range_comp, Subtype.range_coe] at h

theorem compactSpace_and_t2Space_range_of_weakHausdorffSpace {X : Type*} [TopologicalSpace X]
    (hX : WeakHausdorffSpace.{u} X) (K : CompHaus.{u}) (g : C(K, X)) :
    CompactSpace (Set.range g) ∧ T2Space (Set.range g) := by
  refine ⟨isCompact_iff_compactSpace.1 (isCompact_range g.continuous),
    ⟨fun ⟨x, hx⟩ ⟨y, hy⟩ hxy => ?_⟩⟩
  have hxy' : x ≠ y := fun h => hxy (Subtype.ext h)
  have hc : ∀ z : X, IsClosed (g ⁻¹' {z}) := fun z =>
    (isClosed_of_finite_of_weakHausdorffSpace hX {z} (Set.finite_singleton z)).preimage
      g.continuous
  obtain ⟨U, V, hU, hV, hxU, hyV, hUV⟩ := normal_separation (hc x) (hc y)
    (Set.disjoint_left.2 fun k hkx hky => hxy' ((Set.mem_singleton_iff.1 hkx).symm.trans hky))
  refine ⟨Subtype.val ⁻¹' (g '' Uᶜ)ᶜ, Subtype.val ⁻¹' (g '' Vᶜ)ᶜ,
    (isClosed_image_compl_of_weakHausdorffSpace hX K g hU).isOpen_compl.preimage
      continuous_subtype_val,
    (isClosed_image_compl_of_weakHausdorffSpace hX K g hV).isOpen_compl.preimage
      continuous_subtype_val, ?_, ?_, ?_⟩
  · rintro ⟨k, hk, rfl⟩
    exact hk (hxU rfl)
  · rintro ⟨k, hk, rfl⟩
    exact hk (hyV rfl)
  · refine Set.disjoint_left.2 fun ⟨z, k, hk⟩ h1 h2 => ?_
    exact Set.disjoint_left.1 hUV (by_contra fun h => h1 ⟨k, h, hk⟩)
      (by_contra fun h => h2 ⟨k, h, hk⟩)

theorem t1Space_and_not_weakHausdorffSpace_cofinite_of_infinite (α : Type*) [Infinite α] :
    T1Space (CofiniteTopology α) ∧ ¬ WeakHausdorffSpace.{u} (CofiniteTopology α) := by
  refine ⟨inferInstance, fun h => ?_⟩
  let e : ℕ ↪ α := Infinite.natEmbedding α
  let f : ULift.{u} (OnePoint ℕ) → CofiniteTopology α :=
    fun x => CofiniteTopology.of (e (CofiniteTopology.of.symm (evenCode x.down)))
  have hf : Function.Injective f := fun x y hxy => ULift.ext _ _ <| evenCode_injective <|
    CofiniteTopology.of.symm.injective <| e.injective <| CofiniteTopology.of.injective hxy
  have hcont : Continuous f := by
    refine continuous_iff_isClosed.2 fun s hs => ?_
    rcases CofiniteTopology.isClosed_iff.1 hs with rfl | hfin
    · exact isClosed_univ
    · exact (hfin.preimage hf.injOn).isClosed
  have hc := h.isClosed_range (CompHaus.of (ULift.{u} (OnePoint ℕ))) ⟨f, hcont⟩
  rcases CofiniteTopology.isClosed_iff.1 hc with hu | hfin
  · obtain ⟨⟨x⟩, hx⟩ : CofiniteTopology.of (e 1) ∈ Set.range f := by
      change _ ∈ Set.range (⟨f, hcont⟩ : C(CompHaus.of (ULift.{u} (OnePoint ℕ)), _))
      rw [hu]
      exact Set.mem_univ _
    have hx' := e.injective (CofiniteTopology.of.injective hx)
    induction x using OnePoint.rec <;>
      simp only [evenCode, Equiv.symm_apply_apply, OnePoint.elim_infty, OnePoint.elim_some]
        at hx' <;> omega
  · exact Set.infinite_range_of_injective hf hfin

theorem not_exists_closed_infinite_range_cofinite (α : Type*) :
    ¬ ∃ (K : CompHaus.{u}) (g : C(K, CofiniteTopology α)),
      IsClosed (Set.range g) ∧ (Set.range g).Infinite ∧ Set.range g ≠ Set.univ := by
  rintro ⟨K, g, hc, hi, hu⟩
  rcases CofiniteTopology.isClosed_iff.1 hc with h | h
  · exact hu h
  · exact hi h

theorem weakHausdorffSpace_circle : WeakHausdorffSpace.{u} Circle :=
  weakHausdorffSpace_of_t2 Circle

theorem isClosed_of_finite_circle (s : Set Circle) (hs : s.Finite) : IsClosed s :=
  isClosed_of_finite_of_weakHausdorffSpace weakHausdorffSpace_circle.{0} s hs

noncomputable def upperArc : C(CompHaus.of unitInterval, Circle) :=
  ⟨fun t => Circle.exp (Real.pi * t), by fun_prop⟩

theorem upperArc_injective : Function.Injective upperArc := by
  intro s t h
  have hs := s.2
  have ht := t.2
  have h' := Circle.exp_injOn_Icc (a := 0) (b := Real.pi) (by linarith [Real.pi_pos])
    ⟨by nlinarith [Real.pi_pos, hs.1], by nlinarith [Real.pi_pos, hs.2]⟩
    ⟨by nlinarith [Real.pi_pos, ht.1], by nlinarith [Real.pi_pos, ht.2]⟩ h
  exact Subtype.ext (mul_left_cancel₀ Real.pi_ne_zero h')

theorem upperArc_ne_neg_I (t : unitInterval) : upperArc t ≠ Circle.exp (-(Real.pi / 2)) := by
  intro h
  have h' := congrArg (fun z : Circle => (z : ℂ).im) h
  simp only [upperArc, ContinuousMap.coe_mk, Circle.coe_exp, Complex.exp_ofReal_mul_I_im,
    Real.sin_neg, Real.sin_pi_div_two] at h'
  have := Real.sin_nonneg_of_nonneg_of_le_pi (x := Real.pi * t) (by nlinarith [Real.pi_pos, t.2.1])
    (by nlinarith [Real.pi_pos, t.2.2])
  linarith

theorem exists_arc_circle :
    ∃ (K : CompHaus.{0}) (g : C(K, Circle)),
      IsClosed (Set.range g) ∧ (Set.range g).Infinite ∧ Set.range g ≠ Set.univ := by
  have : Infinite (CompHaus.of unitInterval) := (Set.Icc_infinite zero_lt_one).to_subtype
  refine ⟨_, upperArc, weakHausdorffSpace_circle.isClosed_range _ _,
    Set.infinite_range_of_injective upperArc_injective, fun h => ?_⟩
  obtain ⟨t, ht⟩ : Circle.exp (-(Real.pi / 2)) ∈ Set.range upperArc := h ▸ Set.mem_univ _
  exact upperArc_ne_neg_I t ht

theorem not_weakHausdorffSpace_cofinite_circle :
    T1Space (CofiniteTopology Circle) ∧ ¬ WeakHausdorffSpace.{u} (CofiniteTopology Circle) ∧
      ¬ ∃ (K : CompHaus.{0}) (g : C(K, CofiniteTopology Circle)),
        IsClosed (Set.range g) ∧ (Set.range g).Infinite ∧ Set.range g ≠ Set.univ := by
  have : Infinite (CompHaus.of unitInterval) := (Set.Icc_infinite zero_lt_one).to_subtype
  have : Infinite Circle := Infinite.of_injective _ upperArc_injective
  exact ⟨(t1Space_and_not_weakHausdorffSpace_cofinite_of_infinite.{u} Circle).1,
    (t1Space_and_not_weakHausdorffSpace_cofinite_of_infinite.{u} Circle).2,
    not_exists_closed_infinite_range_cofinite Circle⟩

def Cocountable (α : Type*) := α

@[instance_reducible]
def Cocountable.topologicalSpace (α : Type*) : TopologicalSpace (Cocountable α) where
  IsOpen s := s.Nonempty → sᶜ.Countable
  isOpen_univ _ := by
    rw [Set.compl_univ]
    exact Set.countable_empty
  isOpen_inter s t := by
    rintro hs ht ⟨x, hxs, hxt⟩
    rw [Set.compl_inter]
    exact (hs ⟨x, hxs⟩).union (ht ⟨x, hxt⟩)
  isOpen_sUnion := by
    rintro s h ⟨x, t, hts, hzt⟩
    rw [Set.compl_sUnion]
    exact Set.Countable.mono (Set.sInter_subset_of_mem (Set.mem_image_of_mem _ hts))
      (h t hts ⟨x, hzt⟩)

attribute [local instance] Cocountable.topologicalSpace

namespace Cocountable

variable {α : Type*}

def of : α ≃ Cocountable α := Equiv.refl α

theorem isOpen_iff {s : Set (Cocountable α)} : IsOpen s ↔ s.Nonempty → sᶜ.Countable := Iff.rfl

theorem isClosed_iff {s : Set (Cocountable α)} : IsClosed s ↔ s = Set.univ ∨ s.Countable := by
  simp only [← isOpen_compl_iff, isOpen_iff, compl_compl, imp_iff_not_or,
    Set.not_nonempty_iff_eq_empty, Set.compl_empty_iff]

theorem isClosed_of_countable {s : Set (Cocountable α)} (hs : s.Countable) : IsClosed s :=
  isClosed_iff.2 (Or.inr hs)

theorem t1Space : T1Space (Cocountable α) :=
  ⟨fun x => isClosed_of_countable (Set.countable_singleton x)⟩

theorem finite_of_countable_subset_isCompact {K C : Set (Cocountable α)} (hK : IsCompact K)
    (hC : C.Countable) (hCK : C ⊆ K) : C.Finite := by
  classical
  obtain ⟨F, hF⟩ := hK.elim_directed_cover (fun F : Finset (Cocountable α) => Cᶜ ∪ ↑F)
    (fun F => isOpen_iff.2 fun _ => hC.mono (by
      intro x
      simp only [Set.compl_union, compl_compl, Set.mem_inter_iff, Set.mem_compl_iff,
        Finset.mem_coe]
      tauto))
    (fun x _ => Set.mem_iUnion.2 ⟨{x}, Or.inr (Finset.mem_singleton_self x)⟩)
    (fun F G => ⟨F ∪ G, by
      intro x
      simp only [Set.mem_union, Set.mem_compl_iff, Finset.mem_coe, Finset.coe_union]
      tauto, by
      intro x
      simp only [Set.mem_union, Set.mem_compl_iff, Finset.mem_coe, Finset.coe_union]
      tauto⟩)
  refine F.finite_toSet.subset fun x hx => ?_
  rcases hF (hCK hx) with h | h
  · exact absurd hx h
  · exact h

theorem finite_of_isCompact {K : Set (Cocountable α)} (hK : IsCompact K) : K.Finite := by
  by_contra h
  let f : ℕ → Cocountable α := fun n => (Set.Infinite.natEmbedding K h n : Cocountable α)
  have hf : Function.Injective f :=
    Subtype.val_injective.comp (Set.Infinite.natEmbedding K h).injective
  exact Set.infinite_range_of_injective hf <| finite_of_countable_subset_isCompact hK
    (Set.countable_range f) (by rintro _ ⟨n, rfl⟩; exact Subtype.prop _)

end Cocountable

attribute [local instance] Cocountable.t1Space

theorem weakHausdorffSpace_cocountable : WeakHausdorffSpace.{u} (Cocountable ℝ) :=
  ⟨fun _ g => (Cocountable.finite_of_isCompact (isCompact_range g.continuous)).isClosed⟩

theorem t1Space_and_not_t2Space_cocountable :
    T1Space (Cocountable ℝ) ∧ ¬ T2Space (Cocountable ℝ) := by
  refine ⟨inferInstance, fun _ => ?_⟩
  obtain ⟨u, v, hu, hv, hxu, hyv, huv⟩ :=
    t2_separation (Cocountable.of.injective.ne (zero_ne_one (α := ℝ)))
  have h := (Cocountable.isOpen_iff.1 hu ⟨_, hxu⟩).union (Cocountable.isOpen_iff.1 hv ⟨_, hyv⟩)
  rw [← Set.compl_inter, huv.inter_eq, Set.compl_empty] at h
  exact Cardinal.not_countable_real h

theorem not_weakHausdorffSpace_cofinite_real :
    T1Space (CofiniteTopology ℝ) ∧ ¬ WeakHausdorffSpace.{u} (CofiniteTopology ℝ) :=
  t1Space_and_not_weakHausdorffSpace_cofinite_of_infinite ℝ

theorem finite_range_cocountable (K : CompHaus.{u}) (g : C(K, Cocountable ℝ)) :
    (Set.range g).Finite :=
  Cocountable.finite_of_isCompact (isCompact_range g.continuous)

theorem compactSpace_and_t2Space_range_cocountable (K : CompHaus.{u}) (g : C(K, Cocountable ℝ)) :
    CompactSpace (Set.range g) ∧ T2Space (Set.range g) :=
  compactSpace_and_t2Space_range_of_weakHausdorffSpace weakHausdorffSpace_cocountable K g

theorem isClosed_of_finite_cocountable (s : Set (Cocountable ℝ)) (hs : s.Finite) : IsClosed s :=
  isClosed_of_finite_of_weakHausdorffSpace weakHausdorffSpace_cocountable.{0} s hs

theorem isCompactlyClosed_cocountable (s : Set (Cocountable ℝ)) : IsCompactlyClosed.{u} s := by
  intro K g
  have h : g ⁻¹' s = g ⁻¹' (s ∩ Set.range g) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_range, exists_apply_eq_apply,
      and_true]
  rw [h]
  exact (Cocountable.isClosed_of_countable
    ((finite_range_cocountable K g).subset Set.inter_subset_right).countable).preimage g.continuous

theorem not_uCompactlyGeneratedSpace_cocountable :
    ¬ UCompactlyGeneratedSpace.{u} (Cocountable ℝ) := by
  intro h
  have hc := (uCompactlyGeneratedSpace_iff_isCompactlyClosed _).1 h
    (Cocountable.of '' Set.Ici (0 : ℝ)) (isCompactlyClosed_cocountable _)
  rcases Cocountable.isClosed_iff.1 hc with hu | hc
  · have : Cocountable.of (-1 : ℝ) ∈ Cocountable.of '' Set.Ici (0 : ℝ) := hu ▸ Set.mem_univ _
    obtain ⟨x, hx, hx'⟩ := this
    linarith [Set.mem_Ici.1 hx, Cocountable.of.injective hx']
  · apply Cardinal.not_countable_real
    have h1 : (Set.Ici (0 : ℝ)).Countable := by
      simpa only [Equiv.symm_image_image] using hc.image Cocountable.of.symm
    have h2 : (Set.Iic (0 : ℝ)).Countable := by
      have := h1.image Neg.neg
      simpa only [Set.image_neg_eq_neg, Set.neg_Ici, neg_zero] using this
    simpa only [Set.Ici_union_Iic] using h1.union h2

theorem isClosed_preimage_coe_of_isCompact_onePoint_rat {S : Set (OnePoint ℚ)}
    (hS : IsCompact S) : IsClosed ((↑) ⁻¹' S : Set ℚ) := by
  refine CompactlyGeneratedSpace.isClosed fun A hA => ?_
  have h1 : IsCompact (S ∩ (↑) '' A) := hS.inter_right (isClosed_image_coe.2 ⟨hA.isClosed, hA⟩)
  have h2 := (isOpenEmbedding_coe.isInducing.isCompact_preimage_iff
    (Set.inter_subset_right.trans (Set.image_subset_range _ _))).2 h1
  rw [Set.preimage_inter, Set.preimage_image_eq _ coe_injective] at h2
  exact h2.isClosed

theorem isClosed_of_isCompact_onePoint_rat {S : Set (OnePoint ℚ)} (hS : IsCompact S) :
    IsClosed S := by
  by_cases h : ∞ ∈ S
  · exact (isClosed_iff_of_mem h).2 (isClosed_preimage_coe_of_isCompact_onePoint_rat hS)
  · refine (isClosed_iff_of_notMem h).2 ⟨isClosed_preimage_coe_of_isCompact_onePoint_rat hS, ?_⟩
    refine (isOpenEmbedding_coe.isInducing.isCompact_preimage_iff fun x hx => ?_).2 hS
    induction x using OnePoint.rec
    · exact absurd hx h
    · exact ⟨_, rfl⟩

theorem weakHausdorffSpace_onePoint_rat : WeakHausdorffSpace.{u} (OnePoint ℚ) :=
  ⟨fun _ g => isClosed_of_isCompact_onePoint_rat (isCompact_range g.continuous)⟩

theorem not_t2Space_onePoint_rat : ¬ T2Space (OnePoint ℚ) := by
  intro _
  obtain ⟨u, v, hu, hv, h0u, hiv, huv⟩ := t2_separation (coe_ne_infty (0 : ℚ))
  have hC : IsCompact ((↑) ⁻¹' v : Set ℚ)ᶜ := ((isOpen_iff_of_mem' hiv).1 hv).1
  have hsub : ((↑) ⁻¹' u : Set ℚ) ⊆ interior ((↑) ⁻¹' v : Set ℚ)ᶜ :=
    interior_maximal (fun _ hx hxv => Set.disjoint_left.1 huv hx hxv)
      (hu.preimage continuous_coe)
  rw [Rat.interior_compact_eq_empty hC] at hsub
  exact hsub h0u

theorem sequentialSpace_onePoint_rat : SequentialSpace (OnePoint ℚ) := by
  refine ⟨fun s hs => ?_⟩
  have hT : IsClosed ((↑) ⁻¹' s : Set ℚ) :=
    IsSeqClosed.isClosed fun x p hx hp => hs hx ((continuous_coe.tendsto p).comp hp)
  by_cases h : ∞ ∈ s
  · exact (isClosed_iff_of_mem h).2 hT
  refine (isClosed_iff_of_notMem h).2 ⟨hT, IsSeqCompact.isCompact fun x hx => ?_⟩
  by_contra hno
  apply h
  refine hs (x := fun n => (x n : OnePoint ℚ)) hx (tendsto_coe_infty.comp ?_)
  rw [coclosedCompact_eq_cocompact, hasBasis_cocompact.tendsto_right_iff]
  intro K hK
  by_contra hK'
  obtain ⟨a, haK, φ, hφ, hlim⟩ := hK.tendsto_subseq' (not_eventually.1 hK' |>.mono fun _ h => by
    simpa only [Set.mem_compl_iff, not_not] using h)
  exact hno ⟨a, hT.mem_of_tendsto hlim (Eventually.of_forall fun n => hx _), φ, hφ, hlim⟩

theorem uCompactlyGeneratedSpace_onePoint_rat : UCompactlyGeneratedSpace.{u} (OnePoint ℚ) :=
  have := sequentialSpace_onePoint_rat
  inferInstance

theorem exists_cgwhTop_onePoint_rat : ∃ X : CGWHTop.{u, 0}, Nonempty (X.obj ≃ₜ OnePoint ℚ) :=
  have := uCompactlyGeneratedSpace_onePoint_rat.{u}
  ⟨⟨CompactlyGenerated.of (OnePoint ℚ), weakHausdorffSpace_onePoint_rat⟩,
    ⟨Homeomorph.refl _⟩⟩

theorem compactSpace_and_t2Space_range_onePoint_rat (K : CompHaus.{u}) (g : C(K, OnePoint ℚ)) :
    CompactSpace (Set.range g) ∧ T2Space (Set.range g) :=
  compactSpace_and_t2Space_range_of_weakHausdorffSpace weakHausdorffSpace_onePoint_rat K g

noncomputable def natToRatInfty : C(CompHaus.of (OnePoint ℕ), OnePoint ℚ) :=
  ⟨OnePoint.map (Nat.cast : ℕ → ℚ), continuous_map continuous_of_discreteTopology (by
    rw [coclosedCompact_eq_cocompact, coclosedCompact_eq_cocompact, cocompact_eq_atTop,
      hasBasis_cocompact.tendsto_right_iff]
    intro K hK
    obtain ⟨b, hb⟩ := hK.bddAbove
    filter_upwards [tendsto_natCast_atTop_atTop.eventually_gt_atTop b] with n hn hnK
    exact absurd (hb hnK) (not_le.2 hn))⟩

theorem not_t2Space_and_exists_range_onePoint_rat :
    ¬ T2Space (OnePoint ℚ) ∧ ∃ (K : CompHaus.{0}) (g : C(K, OnePoint ℚ)),
      IsClosed (Set.range g) ∧ (Set.range g).Infinite ∧ ∞ ∈ Set.range g ∧
        Set.range g ≠ Set.univ := by
  refine ⟨not_t2Space_onePoint_rat, _, natToRatInfty,
    weakHausdorffSpace_onePoint_rat.isClosed_range _ _, ?_, ⟨∞, rfl⟩, fun h => ?_⟩
  · refine Set.infinite_range_of_injective fun x y hxy => ?_
    exact Option.map_injective Nat.cast_injective hxy
  · obtain ⟨x, hx⟩ : ((1 / 2 : ℚ) : OnePoint ℚ) ∈ Set.range natToRatInfty :=
      h ▸ Set.mem_univ _
    induction x using OnePoint.rec with
    | infty => exact infty_ne_coe _ hx
    | coe n =>
      have h' : (n : ℚ) = 1 / 2 := coe_injective hx
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · rw [Nat.cast_zero] at h'
        linarith
      · linarith [Nat.one_le_cast (α := ℚ) |>.2 hn]

end CGWHTop.Sanity

namespace CGWHTop.Sanity

/-- A continuous image of a compact Hausdorff space of any universe in `X : Type v` is the image
of a compact Hausdorff space of `Type v`: the space of ultrafilters on the image. -/
theorem exists_compHaus_range_eq {X : Type v} [TopologicalSpace X] {K : Type u}
    [TopologicalSpace K] [CompactSpace K] [T2Space K] (g : C(K, X)) :
    ∃ (L : CompHaus.{v}) (h : C(L, X)), Set.range h = Set.range g := by
  choose s hs using fun x : Set.range g => x.2
  refine ⟨CompHaus.of (Ultrafilter (Set.range g)),
    g.comp ⟨Ultrafilter.extend s, continuous_ultrafilter_extend s⟩, ?_⟩
  refine le_antisymm ?_ ?_
  · rintro _ ⟨F, rfl⟩
    exact ⟨_, rfl⟩
  rintro _ ⟨k, rfl⟩
  refine ⟨(pure ⟨g k, k, rfl⟩ : Ultrafilter (Set.range g)), ?_⟩
  change g (Ultrafilter.extend s (pure _)) = g k
  rw [← Function.comp_apply (f := Ultrafilter.extend s), ultrafilter_extend_extends, hs]

/-- The universe of the test spaces is harmless from that of `X` upwards: if the images of the
compact Hausdorff spaces of `Type v` are closed in `X : Type v`, so are the images of the compact
Hausdorff spaces of every universe. -/
theorem isClosed_range_of_weakHausdorffSpace {X : Type v} [TopologicalSpace X]
    [WeakHausdorffSpace.{v} X] {K : Type u} [TopologicalSpace K] [CompactSpace K] [T2Space K]
    (g : C(K, X)) : IsClosed (Set.range g) := by
  obtain ⟨L, h, hh⟩ := exists_compHaus_range_eq g
  exact hh ▸ WeakHausdorffSpace.isClosed_range L h

/-- Hence the notion at the universe of `X` is the notion at every universe above it. -/
theorem weakHausdorffSpace_max_iff (X : Type v) [TopologicalSpace X] :
    WeakHausdorffSpace.{max u v} X ↔ WeakHausdorffSpace.{v} X := by
  refine ⟨fun h => ⟨fun K g => ?_⟩, fun h => ⟨fun K g => isClosed_range_of_weakHausdorffSpace g⟩⟩
  have := h.isClosed_range (CompHaus.of (ULift.{u} K))
    (g.comp ⟨ULift.down, continuous_uliftDown⟩)
  convert this using 1
  ext x
  exact ⟨fun ⟨k, hk⟩ => ⟨⟨k⟩, hk⟩, fun ⟨k, hk⟩ => ⟨k.down, hk⟩⟩

/-- A set is closed in the compactly generated topology exactly when its preimage in every compact
Hausdorff test space is closed. -/
theorem isClosed_compactlyGenerated_iff {Z : Type v} [TopologicalSpace Z] (A : Set Z) :
    IsClosed[compactlyGenerated.{u} Z] A ↔
      ∀ (S : CompHaus.{u}) (g : C(S, Z)), IsClosed (g ⁻¹' A) := by
  rw [compactlyGenerated, isClosed_coinduced, isClosed_sigma_iff]
  exact ⟨fun h S g => h ⟨S, g⟩, fun h i => h i.1 i.2⟩

/-- If the preimages of `A` in the compact Hausdorff spaces of `Type v` are closed, so are its
preimages in the compact Hausdorff spaces of every universe. Let `k` lie in the closure of the
preimage and let `z` be its image. Choose a point of the preimage in each finite intersection of
closed neighbourhoods of `k` that are mapped into given open neighbourhoods of `z`; a limit `k'`
of these points along an ultrafilter has its image `y` in every neighbourhood of `z`. The
ultrafilters on the finite sets of neighbourhoods form a test space of `Type v`, which puts `y`
in `A`; the sequence constant at `y` with limit `z` then puts `z` in `A`. -/
theorem isClosed_preimage_of_forall_compHaus {Z : Type v} [TopologicalSpace Z] {A : Set Z}
    (hA : ∀ (L : CompHaus.{v}) (h : C(L, Z)), IsClosed (h ⁻¹' A))
    {K : Type u} [TopologicalSpace K] [CompactSpace K] [T2Space K] (g : C(K, Z)) :
    IsClosed (g ⁻¹' A) := by
  refine closure_subset_iff_isClosed.1 fun k hk => ?_
  let ι : Type v := {U : Set Z // IsOpen U ∧ g k ∈ U}
  have hC : ∀ U : ι, ∃ C ∈ 𝓝 k, IsClosed C ∧ C ⊆ g ⁻¹' U.1 := fun U =>
    exists_mem_nhds_isClosed_subset ((U.2.1.preimage g.continuous).mem_nhds U.2.2)
  choose C hCk hCc hCU using hC
  have hb : ∀ J : Finset ι, ∃ b, b ∈ (⋂ U ∈ J, C U) ∩ g ⁻¹' A := fun J =>
    mem_closure_iff_nhds.1 hk _ ((Filter.biInter_finset_mem J).2 fun U _ => hCk U)
  choose b hb using hb
  let L : CompHaus.{v} := CompHaus.of (Ultrafilter (Finset ι))
  let h : C(L, Z) := g.comp ⟨Ultrafilter.extend b, continuous_ultrafilter_extend b⟩
  have hpure : ∀ J : Finset ι, h (pure J : Ultrafilter (Finset ι)) ∈ A := fun J => by
    change g (Ultrafilter.extend b (pure J)) ∈ A
    rw [← Function.comp_apply (f := Ultrafilter.extend b), ultrafilter_extend_extends]
    exact (hb J).2
  have hall : ∀ F : Ultrafilter (Finset ι), h F ∈ A := fun F =>
    (hA L h).closure_subset_iff.2 (Set.range_subset_iff.2 hpure) (denseRange_pure F)
  let F : Ultrafilter (Finset ι) := Ultrafilter.of Filter.atTop
  have hF : Filter.Tendsto b F (𝓝 (Ultrafilter.extend b F)) :=
    ultrafilter_extend_eq_iff.1 rfl
  have hy : ∀ U : ι, g (Ultrafilter.extend b F) ∈ U.1 := fun U =>
    hCU U ((hCc U).mem_of_tendsto hF (Ultrafilter.of_le Filter.atTop
      (Filter.mem_atTop_sets.2 ⟨{U}, fun J hJ =>
        Set.mem_iInter₂.1 (hb J).1 U (hJ (Finset.mem_singleton_self U))⟩)))
  let s : ULift.{v} (OnePoint ℕ) → Z := fun n =>
    n.down.elim (g k) fun _ => g (Ultrafilter.extend b F)
  have hs : Continuous s := by
    refine continuous_def.2 fun U hU => ?_
    by_cases hz : g k ∈ U
    · convert isOpen_univ
      refine Set.eq_univ_of_forall fun n => ?_
      obtain ⟨n⟩ := n
      induction n using OnePoint.rec
      · exact hz
      · exact hy ⟨U, hU, hz⟩
    · by_cases hyU : g (Ultrafilter.extend b F) ∈ U
      · convert (isOpen_compl_singleton (x := (OnePoint.infty : OnePoint ℕ))).preimage
          continuous_uliftDown
        ext n
        obtain ⟨n⟩ := n
        induction n using OnePoint.rec
        · simpa [s] using hz
        · simpa [s] using hyU
      · convert isOpen_empty
        refine Set.eq_empty_of_forall_notMem fun n => ?_
        obtain ⟨n⟩ := n
        induction n using OnePoint.rec
        · exact hz
        · exact hyU
  have hcl : IsClosed ((s ∘ ULift.up) ⁻¹' A) :=
    (hA (CompHaus.of (ULift.{v} (OnePoint ℕ))) ⟨s, hs⟩).preimage continuous_uliftUp
  have hsub : Set.range ((↑) : ℕ → OnePoint ℕ) ⊆ (s ∘ ULift.up) ⁻¹' A := by
    rintro _ ⟨n, rfl⟩
    exact hall F
  exact hcl.closure_subset_iff.2 hsub (OnePoint.denseRange_coe (OnePoint.infty : OnePoint ℕ))

/-- Hence the compactly generated topology of `Z : Type v` is the same for the test spaces of
`Type v` and for those of every universe above. -/
theorem compactlyGenerated_max_eq (Z : Type v) [TopologicalSpace Z] :
    compactlyGenerated.{max u v} Z = compactlyGenerated.{v} Z := by
  refine TopologicalSpace.ext_iff_isClosed.2 fun A => ?_
  rw [isClosed_compactlyGenerated_iff, isClosed_compactlyGenerated_iff]
  refine ⟨fun h L f => ?_, fun h S g => isClosed_preimage_of_forall_compHaus h g⟩
  exact (h (CompHaus.of (ULift.{u} L)) (f.comp ⟨ULift.down, continuous_uliftDown⟩)).preimage
    continuous_uliftUp

/-- The topology on `C(X, Y)` before the compactly generated one is taken is the same for the
test spaces of the universe of `X` and for those of every universe above: a subbasic set
`S(U, f)` depends on `f` only through its image. -/
theorem compHausOpen_max_eq (X : Type v) (Y : Type w) [TopologicalSpace X] [TopologicalSpace Y] :
    ContinuousMap.compHausOpen.{max u v} X Y = ContinuousMap.compHausOpen.{v} X Y := by
  rw [compHausOpen_eq_generateFrom, compHausOpen_eq_generateFrom]
  congr 1
  ext s
  constructor
  · rintro ⟨K, f, U, hU, rfl⟩
    obtain ⟨L, h, hh⟩ := exists_compHaus_range_eq f
    exact ⟨L, h, U, hU, by rw [hh]⟩
  · rintro ⟨L, h, U, hU, rfl⟩
    refine ⟨CompHaus.of (ULift.{u} L), h.comp ⟨ULift.down, continuous_uliftDown⟩, U, hU, ?_⟩
    have hr : Set.range (h.comp ⟨(ULift.down : ULift.{u} L → L), continuous_uliftDown⟩) =
        Set.range h := by
      ext x
      exact ⟨fun ⟨k, hk⟩ => ⟨k.down, hk⟩, fun ⟨k, hk⟩ => ⟨⟨k⟩, hk⟩⟩
    rw [hr]

/-- The universe of the test spaces is harmless from that of `X` and `Y` upwards: the mapping
space built with the compact Hausdorff spaces of any universe above has the same open sets as the
one built with the compact Hausdorff spaces of the universe of `X` and `Y`. -/
theorem isOpen_mappingSpace_max_iff (X Y : TopCat.{w}) (s : Set C(X, Y)) :
    IsOpen (X := TopCat.mappingSpace.{max u w, w} X Y) s ↔
      IsOpen (X := TopCat.mappingSpace.{w, w} X Y) s := by
  change IsOpen[@compactlyGenerated.{max u w} C(X, Y)
      (ContinuousMap.compHausOpen.{max u w} X Y)] s ↔
    IsOpen[@compactlyGenerated.{w} C(X, Y) (ContinuousMap.compHausOpen.{w} X Y)] s
  rw [compHausOpen_max_eq.{u, w, w}, compactlyGenerated_max_eq.{u, w}]

/-- In a weak Hausdorff space two maps from compact Hausdorff spaces agree on a closed subset of
the product: both land in the image of the disjoint union, which is Hausdorff. -/
theorem isClosed_setOf_eq_of_weakHausdorffSpace {Y : Type w} [TopologicalSpace Y]
    (hY : WeakHausdorffSpace.{u} Y) (K L : CompHaus.{u}) (a : C(K, Y)) (b : C(L, Y)) :
    IsClosed {p : K × L | a p.1 = b p.2} := by
  let c : C(CompHaus.of (K ⊕ L), Y) := ⟨Sum.elim a b, a.continuous.sumElim b.continuous⟩
  obtain ⟨-, hT2⟩ := compactSpace_and_t2Space_range_of_weakHausdorffSpace hY _ c
  have ha : Continuous fun k : K => (⟨a k, Sum.inl k, rfl⟩ : Set.range c) :=
    a.continuous.subtype_mk _
  have hb : Continuous fun l : L => (⟨b l, Sum.inr l, rfl⟩ : Set.range c) :=
    b.continuous.subtype_mk _
  convert isClosed_eq (ha.comp continuous_fst) (hb.comp continuous_snd) using 1
  ext p
  simp [Subtype.ext_iff]

/-- For a weak Hausdorff space `Y` the mapping space `map(X, Y)` is weak Hausdorff. -/
theorem weakHausdorffSpace_mappingSpace (X Y : TopCat.{w}) (hY : WeakHausdorffSpace.{u} Y) :
    WeakHausdorffSpace.{u} (TopCat.mappingSpace.{u, w} X Y) := by
  refine ⟨fun K g => UCompactlyGeneratedSpace.isClosed fun L v => ?_⟩
  have hE : IsClosed {p : K × L | g p.1 = v p.2} := by
    have hx : {p : K × L | g p.1 = v p.2} =
        ⋂ x : X, {p : K × L | (show C(X, Y) from g p.1) x = (show C(X, Y) from v p.2) x} := by
      ext p
      simp only [Set.mem_ofPred_eq, Set.mem_iInter]
      exact ⟨fun h x => by rw [h], fun h => ContinuousMap.ext h⟩
    rw [hx]
    refine isClosed_iInter fun x => ?_
    exact isClosed_setOf_eq_of_weakHausdorffSpace hY K L
      ⟨_, (continuous_eval_mappingSpace.{u, w} X Y x).comp g.continuous⟩
      ⟨_, (continuous_eval_mappingSpace.{u, w} X Y x).comp v.continuous⟩
  convert isClosedMap_snd_of_compactSpace (X := K) (Y := L) _ hE using 1
  ext l
  simp only [Set.mem_preimage, Set.mem_range, Set.mem_image, Set.mem_ofPred_eq, Prod.exists,
    exists_eq_right]

/-- So the mapping space of two objects of `T` is an object of `T`. -/
theorem exists_cgwhTop_mappingSpace (X Y : CGWHTop.{u, w}) :
    ∃ Z : CGWHTop.{u, w}, Z.obj = TopCat.mappingSpace.{u, w} X.obj.toTop Y.obj.toTop :=
  ⟨⟨_, weakHausdorffSpace_mappingSpace _ _ Y.property⟩, rfl⟩

/-- The topology of `map(X, Y)` is that of `C(X, Y)` made compactly generated: a set of maps is
open exactly when its preimage under every continuous map from a compact Hausdorff space to
`C(X, Y)` is open. -/
theorem isOpen_mappingSpace_iff (X Y : TopCat.{w}) (s : Set C(X, Y)) :
    IsOpen (X := TopCat.mappingSpace.{u, w} X Y) s ↔
      ∀ (K : CompHaus.{u}) (g : K → C(X, Y)),
        Continuous[_, ContinuousMap.compHausOpen.{u} X Y] g → IsOpen (g ⁻¹' s) := by
  let : TopologicalSpace C(X, Y) := ContinuousMap.compHausOpen.{u} X Y
  change IsOpen[compactlyGenerated.{u} C(X, Y)] s ↔ _
  rw [compactlyGenerated, isOpen_coinduced, isOpen_sigma_iff]
  exact ⟨fun h K g hg => h ⟨K, ⟨g, hg⟩⟩, fun h i => h i.1 i.2 i.2.continuous⟩

/-- Before the compactly generated topology is taken, the maps out of a point carry the topology
of `Y`, through the evaluation at the point. -/
theorem compHausOpen_punit_eq_induced (Y : Type w) [TopologicalSpace Y] :
    ContinuousMap.compHausOpen.{u} PUnit.{v + 1} Y =
      .induced (fun φ : C(PUnit.{v + 1}, Y) => φ PUnit.unit) inferInstance := by
  apply le_antisymm
  · let f : C(CompHaus.of PUnit.{u + 1}, PUnit.{v + 1}) := ContinuousMap.const _ PUnit.unit
    have hpre : Continuous[ContinuousMap.compHausOpen.{u} PUnit.{v + 1} Y,
        ContinuousMap.compactOpen] (fun φ : C(PUnit.{v + 1}, Y) => φ.comp f) :=
      continuous_iInf_dom (i := CompHaus.of PUnit.{u + 1}) (continuous_iInf_dom (i := f)
        continuous_induced_dom)
    exact continuous_iff_le_induced.1 (@Continuous.comp C(PUnit.{v + 1}, Y)
      C(CompHaus.of PUnit.{u + 1}, Y) Y (ContinuousMap.compHausOpen.{u} PUnit.{v + 1} Y)
      ContinuousMap.compactOpen _ (fun φ => φ.comp f) (fun ψ => ψ PUnit.unit)
      (continuous_eval_const PUnit.unit) hpre)
  · refine le_iInf₂ fun K f => continuous_iff_le_induced.1 ?_
    have hc : Continuous[.induced (fun φ : C(PUnit.{v + 1}, Y) => φ PUnit.unit) inferInstance,
        ContinuousMap.compactOpen]
        (fun φ : C(PUnit.{v + 1}, Y) => ContinuousMap.const K (φ PUnit.unit)) :=
      @Continuous.comp _ _ _ (.induced (fun φ : C(PUnit.{v + 1}, Y) => φ PUnit.unit) inferInstance)
        _ ContinuousMap.compactOpen _ _ ContinuousMap.continuous_const' continuous_induced_dom
    exact hc

/-- A computed value: the maps out of a point. The evaluation at the point is a homeomorphism
from `map(pt, Y)` onto `Y` with its compactly generated topology. -/
theorem exists_homeomorph_mappingSpace_punit (Y : TopCat.{w}) :
    ∃ e : TopCat.mappingSpace.{u, w} (TopCat.of PUnit.{w + 1}) Y ≃ₜ
        TopCat.toCompactlyGenerated.{u, w}.obj Y,
      ∀ φ, e φ = (show C(PUnit.{w + 1}, Y) from φ) PUnit.unit := by
  let ev : TopCat.mappingSpace.{u, w} (TopCat.of PUnit.{w + 1}) Y →
      TopCat.toCompactlyGenerated.{u, w}.obj Y :=
    fun φ => (show C(PUnit.{w + 1}, Y) from φ) PUnit.unit
  let c : TopCat.toCompactlyGenerated.{u, w}.obj Y →
      TopCat.mappingSpace.{u, w} (TopCat.of PUnit.{w + 1}) Y :=
    fun y => (ContinuousMap.const PUnit.{w + 1} (show Y from y) : C(PUnit.{w + 1}, Y))
  have hev : Continuous ev :=
    continuous_compactlyGenerated_of_continuous _
      (continuous_eval_mappingSpace.{u, w} (TopCat.of PUnit.{w + 1}) Y PUnit.unit)
  have hid : Continuous[compactlyGenerated.{u} Y, _] (id : Y → Y) :=
    continuous_from_compactlyGenerated id fun _ g => g.continuous
  have hc : Continuous c := by
    refine continuous_compactlyGenerated_of_continuous
      (X := TopCat.toCompactlyGenerated.{u, w}.obj Y)
      (ContinuousMap.compHausOpen.{u} PUnit.{w + 1} Y) ?_
    rw [compHausOpen_punit_eq_induced]
    exact continuous_induced_rng.2 hid
  exact ⟨⟨⟨ev, c, fun φ => ContinuousMap.ext fun _ => rfl, fun _ => rfl⟩, hev, hc⟩, fun _ => rfl⟩

end CGWHTop.Sanity
