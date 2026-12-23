/-
Tests for the space of nearly symmetric paths.
-/
import Canon.Published2.NearlySymmetricPaths
import Canon.HeegaardFloer.Holomorphic.GenericPath.Sanity
import Mathlib.Geometry.Manifold.Instances.Icc
import Mathlib.Topology.Inseparable
import Canon.Lemmas.Supplements.NearlySymmetricPaths.HeegaardDiagrams
import Canon.Lemmas.Supplements.NearlySymmetricPaths.SmoothTopology

/-!
# Tests for the space of nearly symmetric paths

A path belongs to the space if it is a smooth path of almost complex structures and every `J_s`,
`0 ≤ s ≤ 1`, is nearly symmetric; the other `J_s` do not matter.  There are such paths if there are
such structures.  They converge if their coefficients do so with all partial derivatives, and a
property holds for a generic path if it holds on a dense `G_δ` subset of the space.  On the torus
with the meridian and the longitude the constant path at the complex structure belongs to it, and so
does a path that shears it; the constant path at the opposite structure does not.
-/

namespace Published2.NearlySymmetricPathsSanity

open HeegaardFloer NearlySymmetricPaths

open scoped Manifold ContDiff

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {a b : Fin d → Set S} {B : Set S} {V : Set (SymmetricProductSpace S d)}
  {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : S => TangentSpace 𝓘(ℝ, ℂ) p}

/-- The library's set of paths, for the nearly symmetric structures. -/
theorem pathSpace_eq : pathSpace a b B V g =
    nearlySymmetricPaths SymmetricProductSpace.mk V g {F | IsNearlySymmetric a b B V g F} :=
  rfl

/-- The elements are the smooth paths of almost complex structures in `𝒥(j, η, V)`. -/
theorem mem_pathSpace_iff {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)} :
    J ∈ pathSpace a b B V g ↔ IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) J ∧
      ∀ s ∈ Set.Icc (0 : ℝ) 1, IsNearlySymmetric a b B V g (J s) :=
  ⟨fun h => ⟨h.1.1, h.2⟩, fun h =>
    ⟨(GenericPathSanity.isNearlySymmetricPathFor_iff_forall_isNearlySymmetric
      ⟨_, h.2 0 ⟨le_rfl, zero_le_one⟩⟩).2 h, h.2⟩⟩

/-- Only the structures `J_s` with `0 ≤ s ≤ 1` matter. -/
theorem mem_pathSpace_congr {J J' : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)}
    (h : ∀ s ∈ Set.Icc (0 : ℝ) 1, J s = J' s) :
    J ∈ pathSpace a b B V g ↔ J' ∈ pathSpace a b B V g :=
  ⟨fun hJ => ⟨GenericPathSanity.isNearlySymmetricPathFor_congr h hJ.1,
      fun s hs => h s hs ▸ hJ.2 s hs⟩,
    fun hJ => ⟨GenericPathSanity.isNearlySymmetricPathFor_congr (fun s hs => (h s hs).symm) hJ.1,
      fun s hs => (h s hs).symm ▸ hJ.2 s hs⟩⟩

/-- Paths converge in the space if, in every chart, their coefficients converge with all partial
derivatives, uniformly on compact sets of `(s, x)`. -/
theorem tendsto_pathSpace_iff {ι : Type*} {l : Filter ι} {F : ι → pathSpace a b B V g}
    {J : pathSpace a b B V g} :
    Filter.Tendsto F l (nhds J) ↔
      ∀ (x : SymmetricProductSpace S d) (k : ℕ) (K : Set (ℝ × (Fin d → ℂ))),
        let D := Set.Icc (0 : ℝ) 1 ×ˢ (extChartAt 𝓘(ℝ, Fin d → ℂ) x).target
        IsCompact K → K ⊆ D → TendstoUniformlyOn
          (fun i => iteratedFDerivWithin ℝ k (pathInChart 𝓘(ℝ, Fin d → ℂ) (F i).1 x) D)
          (iteratedFDerivWithin ℝ k (pathInChart 𝓘(ℝ, Fin d → ℂ) J.1 x) D) l K :=
  tendsto_subtype_rng.trans (GenericPathSanity.tendsto_nhds_iff_tendstoUniformlyOn _)

/-- There are such paths if and only if there are nearly symmetric structures for the data. -/
theorem pathSpace_nonempty_iff :
    (pathSpace a b B V g).Nonempty ↔ ∃ J, IsNearlySymmetric a b B V g J := by
  refine ⟨fun ⟨J, hJ⟩ => ⟨J 0, hJ.2 0 ⟨le_rfl, zero_le_one⟩⟩, fun h => ?_⟩
  have h' := GenericPathSanity.isNearlySymmetricPathFor_complexStructurePath h
  exact ⟨_, h', fun _ _ => ⟨h.choose_spec.1, h'⟩⟩

/-- The library's generic paths are generic in this space. -/
theorem holdsForGenericPath_iff (h : ∃ J, IsNearlySymmetric a b B V g J)
    {P : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d) → Prop} :
    HoldsForGenericPath h P ↔
      ∃ G : Set (pathSpace a b B V g), IsGδ G ∧ Dense G ∧ ∀ J ∈ G, P J.1 :=
  Iff.rfl

open GenericPathSanity TorusShear in
/-- On the torus with the meridian and the longitude the constant path at the complex structure
belongs to the space, and the constant path at its opposite does not. -/
theorem complexStructurePath_mem_torus :
    complexStructurePath (SymmetricProductSpace AngleTorus 1) ∈
        pathSpace alphaCurve betaCurve markedPoint cornerSet AngleTorus.flatMetric ∧
      (fun _ x => -complexStructure (SymmetricProductSpace AngleTorus 1) x :
          EndomorphismPath 𝓘(ℝ, Fin 1 → ℂ) (SymmetricProductSpace AngleTorus 1)) ∉
        pathSpace alphaCurve betaCurve markedPoint cornerSet AngleTorus.flatMetric := by
  have h := isNearlySymmetric_torus.1
  refine ⟨⟨isNearlySymmetricPathFor_complexStructurePath ⟨_, h⟩, fun _ _ => h⟩, fun h' => ?_⟩
  refine NearlySymmetricTripleSanity.not_isNearlySymmetric_neg_smul_I (d := 1) (fun hu => ?_)
    (h'.2 0 ⟨le_rfl, zero_le_one⟩)
  have hd := isNearlySymmetricData_cornerSet.2.2.2.1
  rw [hu, Set.univ_disjoint] at hd
  exact hd.subset (Set.mem_union_left _ ⟨fun _ => AngleTorus.mk 1 1, fun _ => rfl, rfl⟩)

open GenericPathSanity TorusShear in
/-- On the torus the path that shears the complex structure by the time `s` belongs to the space. It
is not constant. -/
theorem exists_mem_torus_ne :
    ∃ J ∈ pathSpace alphaCurve betaCurve markedPoint cornerSet AngleTorus.flatMetric,
      J 0 = complexStructure (SymmetricProductSpace AngleTorus 1) ∧ J 1 ≠ J 0 := by
  have hJ : IsNearlySymmetricPathFor SymmetricProductSpace.mk cornerSet AngleTorus.flatMetric
      (shearedPath (fun s => s) (complexStructurePath (SymmetricProductSpace AngleTorus 1))) :=
    isNearlySymmetricPathFor_shearedPath contDiff_id
      (fun x hx v => shearGenerator_eq_zero hx v) AngleTorus.flatMetric_mul_I
      (isNearlySymmetricPathFor_complexStructurePath ⟨_, isNearlySymmetric_torus.1⟩)
  have h0 : shearedPath (fun s => s) (complexStructurePath (SymmetricProductSpace AngleTorus 1)) 0 =
      complexStructure (SymmetricProductSpace AngleTorus 1) := by
    funext x
    have h : ∀ t : ℝ, t = 0 → shearAt t x = ContinuousLinearMap.id ℝ (Fin 1 → ℂ) := fun t ht =>
      ContinuousLinearMap.ext fun v => (congrArg (v + ·) ((congrArg (· • _) ht).trans
        (zero_smul ℝ (shearGenerator x v : Fin 1 → ℂ)))).trans (add_zero v)
    exact congrArg₂ (fun A B : (Fin 1 → ℂ) →L[ℝ] (Fin 1 → ℂ) =>
      A.comp ((complexStructure (d := 1) (SymmetricProductSpace AngleTorus 1) x :
        (Fin 1 → ℂ) →L[ℝ] (Fin 1 → ℂ)).comp B)) (h 0 rfl) (h (-0) neg_zero)
  refine ⟨_, ?_, h0, fun h => ?_⟩
  · exact mem_pathSpace_iff.2
      ((isNearlySymmetricPathFor_iff_forall_isNearlySymmetric ⟨_, isNearlySymmetric_torus.1⟩).1 hJ)
  · exact shearedPath_ne (τ := fun s => s) (s := 1) one_ne_zero (fun _ => rfl) fun v =>
      ContinuousLinearMap.ext_iff.1 (congrFun (h.trans h0) crossing) v

end Published2.NearlySymmetricPathsSanity

namespace Supplements.NearlySymmetricPathsSanity

open Set HeegaardFloer GenericPathSanity FloerAnalysis Published2.NearlySymmetricPaths

open scoped Manifold ContDiff Topology

section Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type*} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]

/-- Two paths of endomorphisms are topologically indistinguishable exactly when they agree for
`0 ≤ s ≤ 1`. -/
theorem inseparable_iff {J J' : EndomorphismPath 𝓘(ℝ, E) X} :
    Inseparable J J' ↔ ∀ s ∈ Icc (0 : ℝ) 1, J s = J' s :=
  ⟨fun h _ hs => funext fun x =>
    Inseparable.eq (X := E →L[ℝ] E) (h.map (continuous_apply_point hs x)),
    inseparable_of_eqOn 𝓘(ℝ, E)⟩

/-- A path `J` is smooth on `[0, 1] × TX`, as a subset of `ℝ × TX`, exactly when its restriction to
`[0, 1]` is a smooth map of the manifold with boundary `[0, 1] × TX`. -/
theorem contMDiff_restriction_iff {J : EndomorphismPath 𝓘(ℝ, E) X} :
    ContMDiff ((𝓡∂ 1).prod 𝓘(ℝ, E).tangent) 𝓘(ℝ, E).tangent ∞
        (fun a : Icc (0 : ℝ) 1 × TangentBundle 𝓘(ℝ, E) X =>
          (⟨a.2.1, J a.1 a.2.1 a.2.2⟩ : TangentBundle 𝓘(ℝ, E) X)) ↔
      ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E).tangent) 𝓘(ℝ, E).tangent ∞
        (fun a : ℝ × TangentBundle 𝓘(ℝ, E) X =>
          (⟨a.2.1, J a.1 a.2.1 a.2.2⟩ : TangentBundle 𝓘(ℝ, E) X)) (Icc (0 : ℝ) 1 ×ˢ univ) := by
  constructor
  · intro h
    refine (h.comp_contMDiffOn (((contMDiffOn_projIcc (x := (0 : ℝ)) (y := 1)).comp
      contMDiff_fst.contMDiffOn fun a ha => ha.1).prodMk contMDiff_snd.contMDiffOn)).congr ?_
    rintro ⟨s, v⟩ ⟨hs, -⟩
    simp only [Function.comp_apply]
    rw [projIcc_of_mem zero_le_one hs]
  · intro h
    exact h.comp_contMDiff ((contMDiff_subtypeVal_Icc.comp contMDiff_fst).prodMk contMDiff_snd)
      fun a => ⟨a.1.2, mem_univ _⟩

end Manifold

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {a b : Fin d → Set S} {B : Set S} {V : Set (SymmetricProductSpace S d)}
  {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : S => TangentSpace 𝓘(ℝ, ℂ) p}

/-- **Paths on the unit interval**: if paths that cannot be told apart by open sets are identified,
then the space is the set of the paths in `𝒥(j, η, V)` that are defined on `[0, 1]` alone and
smooth there, as on a manifold with boundary. -/
theorem exists_bijective_restriction :
    ∃ r : SeparationQuotient (pathSpace a b B V g) →
        {K : Icc (0 : ℝ) 1 → EndomorphismField 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d) //
          ContMDiff ((𝓡∂ 1).prod 𝓘(ℝ, Fin d → ℂ).tangent) 𝓘(ℝ, Fin d → ℂ).tangent ∞
            (fun v : Icc (0 : ℝ) 1 × TangentBundle 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d) =>
              (⟨v.2.1, K v.1 v.2.1 v.2.2⟩ :
                TangentBundle 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d))) ∧
          ∀ s, IsNearlySymmetric a b B V g (K s)},
      Function.Bijective r ∧ ∀ J s, (r (SeparationQuotient.mk J)).1 s = J.1 s := by
  set P := pathSpace a b B V g
  have hne : ∀ J : P, ∃ F, IsNearlySymmetric a b B V g F := fun J =>
    ⟨_, J.2.2 0 ⟨le_rfl, zero_le_one⟩⟩
  have hins : ∀ J J' : P, Inseparable J J' ↔ ∀ s ∈ Icc (0 : ℝ) 1, J.1 s = J'.1 s := fun J J' =>
    (Topology.IsInducing.subtypeVal.inseparable_iff).symm.trans inseparable_iff
  refine ⟨SeparationQuotient.lift (fun J => ⟨fun s => J.1 s,
    contMDiff_restriction_iff.2 J.2.1.1.2, fun s => J.2.2 s s.2⟩) fun J J' h =>
      Subtype.ext (funext fun s => (hins J J').1 h s s.2), ⟨?_, ?_⟩, fun J s => rfl⟩
  · intro x y h
    obtain ⟨J, rfl⟩ := SeparationQuotient.surjective_mk x
    obtain ⟨J', rfl⟩ := SeparationQuotient.surjective_mk y
    refine SeparationQuotient.mk_eq_mk.2 ((hins J J').2 fun s hs => ?_)
    exact congrFun (congrArg Subtype.val h) ⟨s, hs⟩
  · rintro ⟨K, hK, hKs⟩
    let J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d) :=
      fun s => K (projIcc 0 1 zero_le_one s)
    have hJ : ∀ s : Icc (0 : ℝ) 1, J s = K s := fun s => congrArg K (projIcc_val zero_le_one s)
    have hmem : J ∈ P := by
      have hs : ∀ s ∈ Icc (0 : ℝ) 1, IsNearlySymmetric a b B V g (J s) := fun s hs => hKs _
      refine ⟨(isNearlySymmetricPathFor_iff_forall_isNearlySymmetric ⟨_, hKs 0⟩).2
        ⟨⟨fun s hs' => (hs s hs').2.1.1 s hs', contMDiff_restriction_iff.1 ?_⟩, hs⟩, hs⟩
      refine hK.congr fun v => ?_
      rw [hJ v.1]
    exact ⟨SeparationQuotient.mk ⟨J, hmem⟩, Subtype.ext (funext hJ)⟩

/-- **The `C^∞` topology**: paths converge exactly when their coefficients in every chart converge
with all derivatives in `s` and the coordinates, uniformly on the compact subsets of `[0, 1]` times
the chart. -/
theorem tendsto_iff {ι : Type*} {l : Filter ι} {F : ι → pathSpace a b B V g}
    {J : pathSpace a b B V g} :
    Filter.Tendsto F l (𝓝 J) ↔ ∀ (x₀ : SymmetricProductSpace S d) (k : ℕ)
      (K : Set (ℝ × (Fin d → ℂ))), IsCompact K →
      K ⊆ Icc (0 : ℝ) 1 ×ˢ (extChartAt 𝓘(ℝ, Fin d → ℂ) x₀).target →
      TendstoUniformlyOn
        (fun i => iteratedFDerivWithin ℝ k (pathInChart 𝓘(ℝ, Fin d → ℂ) (F i).1 x₀)
          (Icc (0 : ℝ) 1 ×ˢ (extChartAt 𝓘(ℝ, Fin d → ℂ) x₀).target))
        (iteratedFDerivWithin ℝ k (pathInChart 𝓘(ℝ, Fin d → ℂ) J.1 x₀)
          (Icc (0 : ℝ) 1 ×ˢ (extChartAt 𝓘(ℝ, Fin d → ℂ) x₀).target)) l K :=
  tendsto_subtype_rng.trans (tendsto_nhds_iff_tendstoUniformlyOn 𝓘(ℝ, Fin d → ℂ))

/-- Every path is the complex structure of the symmetric product at the points of `V`. -/
theorem apply_eq_smul_of_mem {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)}
    (hJ : J ∈ pathSpace a b B V g) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    {x : SymmetricProductSpace S d} (hx : x ∈ V) (v : Fin d → ℂ) : J s x v = Complex.I • v :=
  hJ.1.2.1 s hs x hx v

/-- **The diagonal**: every path is the complex structure of the symmetric product at the
unordered tuples in which a point is repeated or marked. -/
theorem apply_eq_smul {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)}
    (hJ : J ∈ pathSpace a b B V g) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) {p : Fin d → S}
    (hp : ¬ Function.Injective p ∨ ∃ k, p k ∈ B) (v : Fin d → ℂ) :
    J s (SymmetricProductSpace.mk p) v = Complex.I • v :=
  (NearlySymmetricTripleSanity.properties_of_model (hJ.2 s hs)).2.2 p hp v

/-- **Genus two**: for a diagram of genus two, with two curves in each family, some path starts at
the complex structure of the symmetric square and has left it at the time `1`, at an intersection
point of the two tori.  The constant path at the opposite structure is no member. -/
theorem exists_genus_two : ∃ (D : PointedDiagram) (A : AnalyticData D) (x : D.Generator),
    D.genus = 2 ∧ D.d = 2 ∧
      (∃ J ∈ pathSpace (range ∘ D.lower) (range ∘ D.upper) A.marked A.nearDiagonal A.metric,
        J 0 = complexStructure (SymmetricProductSpace D.Surface D.d) ∧
          J 1 x.1 ≠ complexStructure (SymmetricProductSpace D.Surface D.d) x.1) ∧
      (fun _ y => -complexStructure (SymmetricProductSpace D.Surface D.d) y :
          EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)) ∉
        pathSpace (range ∘ D.lower) (range ∘ D.upper) A.marked A.nearDiagonal A.metric := by
  obtain ⟨D, A, x, hg, -, hd, -, hJ⟩ := NearlySymmetricPaths.exists_genus_two
  refine ⟨D, A, x, hg, hd, hJ, fun h => ?_⟩
  have h₁ : -(Complex.I • (fun _ : Fin D.d => (1 : ℂ))) = Complex.I • fun _ => 1 :=
    apply_eq_smul h (left_mem_Icc.2 zero_le_one) (p := fun _ => Classical.arbitrary _)
      (.inl fun h => zero_ne_one (congrArg Fin.val (@h ⟨0, by omega⟩ ⟨1, by omega⟩ rfl))) fun _ => 1
  have h₂ := congrArg Complex.im (congrFun h₁ ⟨0, D.d_pos⟩)
  simp at h₂
  linarith

variable {D : PointedDiagram} (A : NearlySymmetricData D)

/-- **Generic paths move**: the paths for a Heegaard diagram that are different from the complex
structure at a given time and a given point off the closure of `V` form a dense open set. -/
theorem isOpen_and_dense_ne {s₀ : ℝ} (hs₀ : s₀ ∈ Icc (0 : ℝ) 1)
    {x : SymmetricProductSpace D.Surface D.d} (hx : x ∉ closure A.nearDiagonal) :
    IsOpen {J : pathSpace (range ∘ D.lower) (range ∘ D.upper) A.marked A.nearDiagonal A.metric |
        J.1 s₀ x ≠ complexStructure (SymmetricProductSpace D.Surface D.d) x} ∧
      Dense {J : pathSpace (range ∘ D.lower) (range ∘ D.upper) A.marked A.nearDiagonal A.metric |
        J.1 s₀ x ≠ complexStructure (SymmetricProductSpace D.Surface D.d) x} := by
  have hc := (continuous_apply_point (E := Fin D.d → ℂ) hs₀ x).comp (continuous_subtype_val
    (p := (· ∈ pathSpace (range ∘ D.lower) (range ∘ D.upper) A.marked A.nearDiagonal A.metric)))
  exact ⟨(isOpen_compl_singleton (X := (Fin D.d → ℂ) →L[ℝ] (Fin D.d → ℂ))).preimage hc,
    NearlySymmetricPaths.dense_setOf_ne A hs₀ hx _⟩

/-- **Taming is an open condition**: for a Heegaard diagram the paths are open among the smooth
paths of almost complex structures that are the complex structure on `V`. -/
theorem isOpen_setOf_mem :
    IsOpen {J : {J : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d) |
        IsAlmostComplexPath 𝓘(ℝ, Fin D.d → ℂ) J ∧ ∀ s ∈ Icc (0 : ℝ) 1, ∀ x ∈ A.nearDiagonal,
          ∀ v : Fin D.d → ℂ, J s x v = Complex.I • v} |
      J.1 ∈ pathSpace (range ∘ D.lower) (range ∘ D.upper) A.marked A.nearDiagonal A.metric} :=
  NearlySymmetricPaths.isOpen_setOf_mem A

/-- **Generic paths**: for a Heegaard diagram two dense `G_δ` sets of paths have a dense
intersection, so that two properties of generic paths hold together for a generic path. -/
theorem dense_inter {G₁ G₂ : Set (pathSpace (range ∘ D.lower) (range ∘ D.upper) A.marked
      A.nearDiagonal A.metric)} (h₁ : IsGδ G₁) (h₁' : Dense G₁) (h₂ : IsGδ G₂) (h₂' : Dense G₂) :
    Dense (G₁ ∩ G₂) :=
  have : BaireSpace (pathSpace (range ∘ D.lower) (range ∘ D.upper) A.marked A.nearDiagonal
    A.metric) := A.baireSpace_nearlySymmetricPaths
  Dense.inter_of_Gδ h₁ h₂ h₁' h₂'

open TorusShear in
/-- **The topology is finer than that of uniform convergence**: on the torus with the meridian and
the longitude there is a set of paths that is not dense, although every path is a uniform limit of
its elements. -/
theorem exists_uniformly_dense_not_dense :
    ∃ P : Set (pathSpace alphaCurve betaCurve markedPoint cornerSet AngleTorus.flatMetric),
      ¬ Dense P ∧ ∀ J : pathSpace alphaCurve betaCurve markedPoint cornerSet AngleTorus.flatMetric,
        ∃ F : ℕ → P,
        ∀ (x₀ : SymmetricProductSpace AngleTorus 1) (K : Set (ℝ × (Fin 1 → ℂ))), IsCompact K →
          K ⊆ Icc (0 : ℝ) 1 ×ˢ (extChartAt 𝓘(ℝ, Fin 1 → ℂ) x₀).target →
          TendstoUniformlyOn (fun n => pathInChart 𝓘(ℝ, Fin 1 → ℂ) (F n).1.1 x₀)
            (pathInChart 𝓘(ℝ, Fin 1 → ℂ) J.1 x₀) Filter.atTop K := by
  obtain ⟨P, hP, h⟩ := NearlySymmetricPaths.exists_uniformly_dense_not_dense
  refine ⟨P, hP, fun J => ?_⟩
  obtain ⟨F, hF, -, hFJ⟩ := h J
  exact ⟨fun n => ⟨F n, hF n⟩, hFJ⟩

end Supplements.NearlySymmetricPathsSanity
