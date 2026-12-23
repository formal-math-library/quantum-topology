import Canon.Topology.VectorBundle.ContinuousFunctor
import Mathlib.Topology.VectorBundle.Constructions

universe u

open CategoryTheory Bundle Topology FGModuleCat RealIsoCat

namespace ContinuousFunctorLinearAtlas

section Cover

variable {B : Type*} [TopologicalSpace B]

/-- For a real vector bundle `E` with model fibre `F` in Mathlib's sense, every point `b` of the
base lies in the open set of some linear local coordinate system of `E`, namely the one read off
the trivialization `trivializationAt F E b`.
Catalogue: ht-con-the-bundle-t-1-k. -/
theorem exists_mem_linearCoordSystems (F : Type u) [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] (E : B → Type u) [∀ b, AddCommGroup (E b)] [∀ b, Module ℝ (E b)]
    [∀ b, FiniteDimensional ℝ (E b)] [∀ b, TopologicalSpace (E b)]
    [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle ℝ F E] (b : B) :
    ∃ c ∈ linearCoordSystems F E, b ∈ c.baseSet :=
  ⟨_, ⟨⟨trivializationAt F E b, inferInstance⟩, rfl⟩,
    FiberBundle.mem_baseSet_trivializationAt F E b⟩

/-- If each of the families `𝒜 i` of coordinate systems covers the base, then every point `b`
lies in the common open set `⋂ᵢ Uᵢ` of some tuple `c` with `c i ∈ 𝒜 i` for every `i`. -/
theorem exists_tuple_of_forall_exists {k : ℕ} {V : Fin k → RealIsoCat.{u}}
    {ξ : B → Fin k → RealIsoCat.{u}} (𝒜 : ∀ i, Set (LocalCoordSystem (V i) fun b => ξ b i))
    (h𝒜 : ∀ i b, ∃ c ∈ 𝒜 i, b ∈ c.baseSet) (b : B) :
    ∃ c : ∀ i, LocalCoordSystem (V i) (fun b => ξ b i),
      (∀ i, c i ∈ 𝒜 i) ∧ ∀ i, b ∈ (c i).baseSet :=
  ⟨fun i => (h𝒜 i b).choose, fun i => (h𝒜 i b).choose_spec.1,
    fun i => (h𝒜 i b).choose_spec.2⟩

/-- For real vector bundles `E i` with model fibres `F i`, every point `b` of the base lies in
`⋂ᵢ Uᵢ` for some tuple `c` of linear coordinate systems, `c i` one of `E i`: the atlas of the
`k`-variable functor bundle instance reaches every point of the base.
Catalogue: ht-con-the-bundle-t-1-k. -/
theorem exists_linearCoordSystems_tuple {k : ℕ} {F : Fin k → Type u}
    [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace ℝ (F i)] [∀ i, FiniteDimensional ℝ (F i)]
    {E : Fin k → B → Type u} [∀ i b, AddCommGroup (E i b)] [∀ i b, Module ℝ (E i b)]
    [∀ i b, FiniteDimensional ℝ (E i b)] [∀ i b, TopologicalSpace (E i b)]
    [∀ i, TopologicalSpace (TotalSpace (F i) (E i))] [∀ i, FiberBundle (F i) (E i)]
    [∀ i, VectorBundle ℝ (F i) (E i)] (b : B) :
    ∃ c : ∀ i, LocalCoordSystem (mk (F i)) (fun b => mk (E i b)),
      (∀ i, c i ∈ linearCoordSystems (F i) (E i)) ∧ ∀ i, b ∈ (c i).baseSet :=
  exists_tuple_of_forall_exists (fun i => linearCoordSystems (F i) (E i))
    (fun i => exists_mem_linearCoordSystems (F i) (E i)) b

end Cover

section Charts

variable {B : Type*} [TopologicalSpace B]

/-- If the families `𝒜 i` reach every point of the base (a tuple `c`, `c i ∈ 𝒜 i`, with
`b ∈ ⋂ᵢ Uᵢ`), then every point `x` of the total space of `T(ξ₁, …, ξ_k)` is the image of a
point under an admissible chart `functorChart c`: `T(h₁_b, …, h_k_b)` is an isomorphism onto the
fibre over `b`.
Catalogue: ht-con-the-bundle-t-1-k. -/
theorem exists_functorChart_mem_range {k : ℕ} (T : (Fin k → RealIsoCat.{u}) ⥤ RealIsoCat.{u})
    {V : Fin k → RealIsoCat.{u}} {ξ : B → Fin k → RealIsoCat.{u}}
    (𝒜 : ∀ i, Set (LocalCoordSystem (V i) fun b => ξ b i))
    (h𝒜 : ∀ b : B, ∃ c : ∀ i, LocalCoordSystem (V i) (fun b => ξ b i),
      (∀ i, c i ∈ 𝒜 i) ∧ ∀ i, b ∈ (c i).baseSet)
    (x : TotalSpace (FunctorModel T V) (FunctorBundle T ξ)) :
    ∃ c : ∀ i, LocalCoordSystem (V i) (fun b => ξ b i),
      (∀ i, c i ∈ 𝒜 i) ∧ x ∈ Set.range (functorChart (T := T) c) := by
  obtain ⟨b, v⟩ := x
  obtain ⟨c, hc, hb⟩ := h𝒜 b
  refine ⟨c, hc, ?_⟩
  obtain ⟨w, hw⟩ := (toLinearEquiv (T.map fun i => (c i).iso b (hb i))).surjective v
  exact ⟨(⟨b, hb⟩, w), congrArg (TotalSpace.mk b) hw⟩

/-- For real vector bundles `E i`, every point of the total space of `T(ξ₁, …, ξ_k)` lies in the
image of a chart `functorChart c` built from linear coordinate systems `c i` of the `E i`: the
charts of the `k`-variable instance cover the whole total space.
Catalogue: ht-con-the-bundle-t-1-k. -/
theorem functorBundle_exists_chart {k : ℕ} (T : (Fin k → RealIsoCat.{u}) ⥤ RealIsoCat.{u})
    {F : Fin k → Type u} [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace ℝ (F i)]
    [∀ i, FiniteDimensional ℝ (F i)] {E : Fin k → B → Type u} [∀ i b, AddCommGroup (E i b)]
    [∀ i b, Module ℝ (E i b)] [∀ i b, FiniteDimensional ℝ (E i b)]
    [∀ i b, TopologicalSpace (E i b)] [∀ i, TopologicalSpace (TotalSpace (F i) (E i))]
    [∀ i, FiberBundle (F i) (E i)] [∀ i, VectorBundle ℝ (F i) (E i)]
    (x : TotalSpace (FunctorModel T fun i => mk (F i)) (FunctorBundle T fun b i => mk (E i b))) :
    ∃ c : ∀ i, LocalCoordSystem (mk (F i)) (fun b => mk (E i b)),
      (∀ i, c i ∈ linearCoordSystems (F i) (E i)) ∧ x ∈ Set.range (functorChart (T := T) c) :=
  exists_functorChart_mem_range T _ exists_linearCoordSystems_tuple x

variable (F : Type u) [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  (E : B → Type u) [∀ b, AddCommGroup (E b)] [∀ b, Module ℝ (E b)]
  [∀ b, FiniteDimensional ℝ (E b)] [∀ b, TopologicalSpace (E b)]
  [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle ℝ F E]

/-- For a real vector bundle `ξ = (E, F)`, every point of the total space of the dual bundle
`ξ*` (spelled with model fibre `Hom(F, ℝ)`) lies in the image of a chart built from a linear
coordinate system of `E`, the atlas of the dual bundle's topology.
Catalogue: ht-def-dual-vector-bundle-2. -/
theorem dualBundle_exists_chart (x : TotalSpace (Module.Dual ℝ F) (DualBundle E)) :
    ∃ c : ∀ _ : Fin 1, LocalCoordSystem (mk F) (fun b => mk (E b)),
      (∀ i, c i ∈ linearCoordSystems F E) ∧
        x ∈ Set.range (functorChart
          (T := Pi.eval (fun _ : Fin 1 => RealIsoCat.{u}) 0 ⋙ dualFunctor) c) :=
  exists_functorChart_mem_range (Pi.eval (fun _ : Fin 1 => RealIsoCat.{u}) 0 ⋙ dualFunctor)
    (V := fun _ => mk F) (ξ := fun b _ => mk (E b)) (fun _ => linearCoordSystems F E)
    (exists_tuple_of_forall_exists _ fun _ => exists_mem_linearCoordSystems F E) x

variable (F' : Type u) [NormedAddCommGroup F'] [NormedSpace ℝ F'] [FiniteDimensional ℝ F']
  (E' : B → Type u) [∀ b, AddCommGroup (E' b)] [∀ b, Module ℝ (E' b)]
  [∀ b, FiniteDimensional ℝ (E' b)] [∀ b, TopologicalSpace (E' b)]
  [TopologicalSpace (TotalSpace F' E')] [FiberBundle F' E'] [VectorBundle ℝ F' E']

/-- For real vector bundles `ξ = (E, F)` and `η = (E', F')` over the same base, every point of
the base lies in `U ∩ U'` for a pair of linear coordinate systems, the first of `E`, the second
of `E'`: the atlas `(linearCoordSystems F E, linearCoordSystems F' E')` of `ξ ⊗ η` reaches every
point of the base.
Catalogue: ht-def-tensor-product-of-vector-bundles. -/
theorem tensorBundle_exists_tuple (b : B) :
    ∃ c : ∀ i, LocalCoordSystem (![mk F, mk F'] i) (fun b => ![mk (E b), mk (E' b)] i),
      (∀ i, c i ∈ (Fin.cons (linearCoordSystems F E)
        (Fin.cons (linearCoordSystems F' E') finZeroElim) :
          ∀ i, Set (LocalCoordSystem (![mk F, mk F'] i) fun b => ![mk (E b), mk (E' b)] i)) i) ∧
        ∀ i, b ∈ (c i).baseSet := by
  refine exists_tuple_of_forall_exists _ (fun i => ?_) b
  refine Fin.cases ?_ (fun j => ?_) i
  · exact exists_mem_linearCoordSystems F E
  · refine Fin.cases ?_ (fun l => l.elim0) j
    exact exists_mem_linearCoordSystems F' E'

/-- For real vector bundles `ξ = (E, F)` and `η = (E', F')` over the same base, every point of
the total space of `ξ ⊗ η` (spelled with model fibre `F ⊗ F'`) lies in the image of a chart
built from a linear coordinate system of `E` and one of `E'`.
Catalogue: ht-def-tensor-product-of-vector-bundles. -/
theorem tensorBundle_exists_chart
    (x : TotalSpace (TensorProduct ℝ F F') (TensorBundle E E')) :
    ∃ c : ∀ i, LocalCoordSystem (![mk F, mk F'] i) (fun b => ![mk (E b), mk (E' b)] i),
      (∀ i, c i ∈ (Fin.cons (linearCoordSystems F E)
        (Fin.cons (linearCoordSystems F' E') finZeroElim) :
          ∀ i, Set (LocalCoordSystem (![mk F, mk F'] i) fun b => ![mk (E b), mk (E' b)] i)) i) ∧
        x ∈ Set.range (functorChart (T := tensorFunctor) c) :=
  exists_functorChart_mem_range tensorFunctor _ (tensorBundle_exists_tuple F E F' E') x

end Charts

section TrivialPlane

/-- The trivial plane bundle `ℝ × ℝ²` over `ℝ` (Mathlib's `Bundle.Trivial ℝ ℝ²`, a real vector
bundle): every point of `ℝ`, the point `0` included, lies in the open set of a linear coordinate
system.
Catalogue: ht-con-the-bundle-t-1-k. -/
theorem trivialPlane_exists_mem_linearCoordSystems (b : ℝ) :
    ∃ c ∈ linearCoordSystems (Fin 2 → ℝ) (Bundle.Trivial ℝ (Fin 2 → ℝ)), b ∈ c.baseSet :=
  exists_mem_linearCoordSystems _ _ b

/-- The trivial plane bundle over `ℝ` and `T` the evaluation at the one variable: in the
canonical topology of `T(ξ₁)` charted by the linear coordinate systems of `ξ₁`, the zero vector
over `0` is not an isolated point (the line `t ↦ (0, t • (1, 1))` through a chart is continuous
into the total space and meets the point only at `t = 0`). An atlas that misses `0` would make
that point isolated.
Catalogue: ht-con-the-bundle-t-1-k. -/
theorem trivialPlane_not_isOpen_singleton_zero :
    ¬ IsOpen ({⟨(0 : ℝ), 0⟩} : Set (TotalSpace
      (FunctorModel (Pi.eval (fun _ : Fin 1 => RealIsoCat.{0}) 0) fun _ => mk (Fin 2 → ℝ))
      (FunctorBundle (Pi.eval (fun _ : Fin 1 => RealIsoCat.{0}) 0)
        fun b _ => mk (Bundle.Trivial ℝ (Fin 2 → ℝ) b)))) := by
  intro h
  obtain ⟨c, hc, hb⟩ := exists_linearCoordSystems_tuple
    (F := fun _ : Fin 1 => Fin 2 → ℝ) (E := fun _ => Bundle.Trivial ℝ (Fin 2 → ℝ)) (0 : ℝ)
  have hchart : Continuous[_, functorBundleTopology (Pi.eval (fun _ : Fin 1 => RealIsoCat.{0}) 0)
      (V := fun _ => mk (Fin 2 → ℝ)) (ξ := fun b _ => mk (Bundle.Trivial ℝ (Fin 2 → ℝ) b))
      fun _ => linearCoordSystems (Fin 2 → ℝ) (Bundle.Trivial ℝ (Fin 2 → ℝ))]
      (functorChart (T := Pi.eval (fun _ : Fin 1 => RealIsoCat.{0}) 0) c) :=
    continuous_iff_coinduced_le.2 (le_iSup₂_of_le c hc le_rfl)
  let M := FunctorModel (Pi.eval (fun _ : Fin 1 => RealIsoCat.{0}) 0)
    fun _ : Fin 1 => mk (Fin 2 → ℝ)
  have : IsModuleTopology ℝ M := ⟨rfl⟩
  have := IsModuleTopology.toContinuousAdd ℝ M
  let w : M := fun _ => (1 : ℝ)
  have hline : Continuous fun t : ℝ => t • w :=
    IsModuleTopology.continuous_of_linearMap (LinearMap.toSpanSingleton ℝ _ w)
  let g : ℝ → {b // ∀ i, b ∈ (c i).baseSet} × M := fun t => (⟨0, hb⟩, t • w)
  have hg : Continuous g := continuous_const.prodMk hline
  have hopen := continuous_def.1 (hchart.comp hg) _ h
  let L := toLinearMap ((Pi.eval (fun _ : Fin 1 => RealIsoCat.{0}) 0).map
    fun i => (c i).iso 0 (hb i))
  have hL : Function.Injective L := (toLinearEquiv _).injective
  have hw : w ≠ 0 := fun hw => one_ne_zero (congrFun hw 0)
  have hpre : (functorChart (T := Pi.eval (fun _ : Fin 1 => RealIsoCat.{0}) 0) c ∘ g) ⁻¹'
      {⟨(0 : ℝ), 0⟩} = {(0 : ℝ)} := by
    ext t
    simp only [Set.mem_preimage, Function.comp_apply, Set.mem_singleton_iff]
    constructor
    · intro ht
      have h2 : L (t • w) = 0 := eq_of_heq (TotalSpace.mk.inj ht).2
      rw [map_smul, smul_eq_zero] at h2
      exact h2.resolve_right fun h3 => hw (hL (h3.trans (map_zero L).symm))
    · intro ht
      subst ht
      show (TotalSpace.mk (0 : ℝ) (L ((0 : ℝ) • w)) : TotalSpace M
        (FunctorBundle (Pi.eval (fun _ : Fin 1 => RealIsoCat.{0}) 0)
          fun b _ => mk (Bundle.Trivial ℝ (Fin 2 → ℝ) b))) = _
      rw [zero_smul, map_zero]
  rw [hpre] at hopen
  exact not_isOpen_singleton (0 : ℝ) hopen

end TrivialPlane

end ContinuousFunctorLinearAtlas
