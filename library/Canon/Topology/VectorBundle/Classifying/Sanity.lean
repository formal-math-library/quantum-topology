import Canon.Topology.VectorBundle.Classifying

open CategoryTheory Opposite Bundle Set Module FGModuleCat RealIsoCat

noncomputable section

namespace Bundle

section Homotopy

/-- Bundle homotopy is reflexive: the constant family `h_t = f` is a bundle homotopy.
Catalogue: ht-def-bundle-homotopy. -/
theorem BundleMap.homotopic_refl {R : Type*} [Semiring R] {B₁ B₂ F₁ F₂ : Type*}
    {E₁ : B₁ → Type*} {E₂ : B₂ → Type*} [∀ b, AddCommMonoid (E₁ b)] [∀ b, Module R (E₁ b)]
    [∀ b, AddCommMonoid (E₂ b)] [∀ b, Module R (E₂ b)] [TopologicalSpace (TotalSpace F₁ E₁)]
    [TopologicalSpace (TotalSpace F₂ E₂)] (f : BundleMap R F₁ E₁ F₂ E₂) : f.Homotopic f :=
  ⟨⟨fun _ => f, rfl, rfl, f.continuous_toFun.comp continuous_fst⟩⟩

/-- The bundle map from the trivial line over a point onto the fibre over `b` of the
trivial line over `X`, identity on fibres. -/
def pointMap {X : Type} [TopologicalSpace X] (b : X) :
    BundleMap ℝ ℝ (Trivial Unit ℝ) ℝ (Trivial X ℝ) where
  baseMap _ := b
  fiberEquiv _ := LinearEquiv.refl ℝ ℝ
  continuous_toFun := by
    refine (Trivial.isInducing_toProd X ℝ).continuous_iff.2 ?_
    show Continuous fun x : TotalSpace ℝ (Trivial Unit ℝ) => (b, x.snd)
    exact continuous_const.prodMk
      (continuous_snd.comp (Trivial.isInducing_toProd Unit ℝ).continuous)

/-- The bundle maps of the trivial line over a point onto the fibres over `0` and over `1` of the
trivial line over `I` are distinct and bundle-homotopic, through `t ↦ pointMap t`.
Catalogue: ht-def-bundle-homotopy. -/
theorem pointMap_zero_homotopic_one :
    pointMap (0 : unitInterval) ≠ pointMap 1 ∧
      (pointMap (0 : unitInterval)).Homotopic (pointMap 1) := by
  refine ⟨fun h => ?_, ⟨⟨pointMap, rfl, rfl, ?_⟩⟩⟩
  · have h' := congrArg (fun g : BundleMap ℝ ℝ (Trivial Unit ℝ) ℝ (Trivial unitInterval ℝ) =>
      g.baseMap ()) h
    exact zero_ne_one (α := ℝ) (congrArg Subtype.val h')
  · refine (Trivial.isInducing_toProd unitInterval ℝ).continuous_iff.2 ?_
    show Continuous fun p : TotalSpace ℝ (Trivial Unit ℝ) × unitInterval => (p.2, p.1.snd)
    exact continuous_snd.prodMk
      (continuous_snd.comp ((Trivial.isInducing_toProd Unit ℝ).continuous.comp continuous_fst))

/-- The bundle maps of the trivial line over a point onto the fibres over `false` and `true` of the
trivial line over the discrete `Bool` are not bundle-homotopic: a bundle homotopy would give a path
in `Bool` from `false` to `true`. (A family that is continuous for each fixed `t` exists.)
Catalogue: ht-def-bundle-homotopy. -/
theorem not_pointMap_false_homotopic_true : ¬ (pointMap false).Homotopic (pointMap true) := by
  rintro ⟨h⟩
  have hproj : Continuous (TotalSpace.proj : TotalSpace ℝ (Trivial Bool ℝ) → Bool) :=
    continuous_fst.comp (Trivial.isInducing_toProd Bool ℝ).continuous
  have hc : Continuous fun t : unitInterval => (h.toBundleMap t).baseMap () :=
    hproj.comp (h.continuous_toFun.comp
      ((continuous_const (y := (⟨(), 0⟩ : TotalSpace ℝ (Trivial Unit ℝ)))).prodMk continuous_id))
  have key : (h.toBundleMap 0).baseMap () = (h.toBundleMap 1).baseMap () :=
    PreconnectedSpace.constant inferInstance hc
  rw [h.source, h.target] at key
  exact Bool.false_ne_true key

/-- The bundle map of the trivial line over `I` to itself over the base map `x ↦ s · x`,
identity on fibres; `scaleMap 1` is the identity of `I × ℝ`, `scaleMap 0` collapses the base to
`0`. -/
def scaleMap (s : unitInterval) :
    BundleMap ℝ ℝ (Trivial unitInterval ℝ) ℝ (Trivial unitInterval ℝ) where
  baseMap x := s * x
  fiberEquiv _ := LinearEquiv.refl ℝ ℝ
  continuous_toFun := by
    refine (Trivial.isInducing_toProd unitInterval ℝ).continuous_iff.2 ?_
    show Continuous fun x : TotalSpace ℝ (Trivial unitInterval ℝ) => (s * x.proj, x.snd)
    have hi := (Trivial.isInducing_toProd unitInterval ℝ).continuous
    refine Continuous.prodMk ?_ (continuous_snd.comp hi)
    exact (continuous_const.mul (continuous_subtype_val.comp (continuous_fst.comp hi))).subtype_mk _

/-- Inhabitant: the contraction of the base, `h_t = scaleMap (1 - t)`, is a bundle homotopy from
the identity of the trivial line `I × ℝ` to the bundle map collapsing the base to `0`.
Catalogue: ht-def-bundle-homotopy. -/
def scaleHomotopy : BundleMap.Homotopy (scaleMap 1) (scaleMap 0) where
  toBundleMap t := scaleMap (unitInterval.symm t)
  source := congrArg scaleMap unitInterval.symm_zero
  target := congrArg scaleMap unitInterval.symm_one
  continuous_toFun := by
    refine (Trivial.isInducing_toProd unitInterval ℝ).continuous_iff.2 ?_
    show Continuous fun p : TotalSpace ℝ (Trivial unitInterval ℝ) × unitInterval =>
      (unitInterval.symm p.2 * p.1.proj, p.1.snd)
    have hi : Continuous fun p : TotalSpace ℝ (Trivial unitInterval ℝ) × unitInterval =>
        TotalSpace.toProd unitInterval ℝ p.1 :=
      (Trivial.isInducing_toProd unitInterval ℝ).continuous.comp continuous_fst
    refine Continuous.prodMk ?_ (continuous_snd.comp hi)
    exact ((continuous_subtype_val.comp (unitInterval.continuous_symm.comp continuous_snd)).mul
      (continuous_subtype_val.comp (continuous_fst.comp hi))).subtype_mk _

/-- The endpoints of `scaleHomotopy` are distinct bundle maps: the identity moves `1` to `1`,
the collapse moves it to `0`.
Catalogue: ht-def-bundle-homotopy. -/
theorem scaleMap_one_ne_zero : scaleMap 1 ≠ scaleMap 0 := by
  intro h
  have h' := congrArg (fun g : BundleMap ℝ ℝ (Trivial unitInterval ℝ) ℝ (Trivial unitInterval ℝ) =>
    (g.baseMap 1 : ℝ)) h
  simp only [scaleMap, mul_one, Icc.coe_one, Icc.coe_zero, one_ne_zero] at h'

end Homotopy

section CartesianProd

variable {B₁ B₂ : Type*} [TopologicalSpace B₁] [TopologicalSpace B₂]

/-- The Cartesian product of the trivial bundles `B₁ × V` and `B₂ × W` is the trivial
bundle `(B₁ × B₂) × (V ⊕ W)`: it has a linear trivialization with model fibre `V × W` over all of
`B₁ × B₂`.
Catalogue: ht-def-cartesian-product-of-vector-bundles. -/
theorem cartesianProd_trivial (V W : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] :
    ∃ e : Trivialization (V × W) (π (V × W) (CartesianProd (Trivial B₁ V) (Trivial B₂ W))),
      e.baseSet = univ ∧ e.IsLinear ℝ :=
  ⟨((Trivial.trivialization B₁ V).pullback (ContinuousMap.fst : C(B₁ × B₂, B₁))).prod
      ((Trivial.trivialization B₂ W).pullback (ContinuousMap.snd : C(B₁ × B₂, B₂))),
    by simp only [Trivialization.prod_baseSet, Trivialization.pullback_baseSet,
      ContinuousMap.fst_apply, Trivial.trivialization_baseSet, preimage_univ,
      ContinuousMap.snd_apply, inter_self], inferInstance⟩

/-- The fibre of the Cartesian product of two trivial line bundles over `(b₁, b₂)` is a plane: the
fibre is the direct sum `F_{b₁} ⊕ F_{b₂}`, not a tensor product or a single factor.
Catalogue: ht-def-cartesian-product-of-vector-bundles. -/
theorem finrank_cartesianProd_trivial (p : B₁ × B₂) :
    finrank ℝ (CartesianProd (Trivial B₁ ℝ) (Trivial B₂ ℝ) p) = 2 := by
  change finrank ℝ (ℝ × ℝ) = 2
  rw [Module.finrank_prod, Module.finrank_self]

/-- The Cartesian product of two real vector bundles is a real vector bundle with model fibre
`F₁ × F₂`.
Catalogue: ht-def-cartesian-product-of-vector-bundles. -/
theorem cartesianProd_vectorBundle {F₁ F₂ : Type*} [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
    [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] (E₁ : B₁ → Type*) (E₂ : B₂ → Type*)
    [∀ b, AddCommGroup (E₁ b)] [∀ b, Module ℝ (E₁ b)] [∀ b, TopologicalSpace (E₁ b)]
    [TopologicalSpace (TotalSpace F₁ E₁)] [FiberBundle F₁ E₁] [VectorBundle ℝ F₁ E₁]
    [∀ b, AddCommGroup (E₂ b)] [∀ b, Module ℝ (E₂ b)] [∀ b, TopologicalSpace (E₂ b)]
    [TopologicalSpace (TotalSpace F₂ E₂)] [FiberBundle F₂ E₂] [VectorBundle ℝ F₂ E₂] :
    VectorBundle ℝ (F₁ × F₂) (CartesianProd E₁ E₂) :=
  inferInstance

end CartesianProd

section ExternalFunctorBundle

universe u v

variable {k : ℕ} (T : (Fin k → RealIsoCat.{u}) ⥤ RealIsoCat.{u}) {Bs : Fin k → Type v}
  [∀ i, TopologicalSpace (Bs i)] {F : Fin k → Type u} [∀ i, AddCommGroup (F i)]
  [∀ i, Module ℝ (F i)] [∀ i, FiniteDimensional ℝ (F i)] [∀ i, TopologicalSpace (F i)]
  {E : ∀ i, Bs i → Type u} [∀ i b, AddCommGroup (E i b)] [∀ i b, Module ℝ (E i b)]
  [∀ i b, FiniteDimensional ℝ (E i b)] [∀ i, TopologicalSpace (TotalSpace (F i) (E i))]

/-- For linear coordinate systems `(Uᵢ, hᵢ)` of the `ξᵢ` (possibly not global), the product chart
`(U₁ × ⋯ × U_k) × T(V) → E(T(ξ₁, …, ξ_k))`, `(b, v) ↦ T(h₁_{b₁}, …, h_k_{b_k}) v`, is continuous.
Catalogue: ht-con-functor-bundle-construction-over-a-product-of-base-spaces. -/
theorem ExternalFunctorBundle.continuous_functorChart
    (c : ∀ i, LocalCoordSystem (mk (F i)) fun b => mk (E i b))
    (hc : ∀ i, c i ∈ linearCoordSystems (F i) (E i)) :
    Continuous (functorChart (T := T) (V := fun i => mk (F i))
      (ξ := fun (b : ∀ i, Bs i) i => mk (E i (b i)))
      fun i => (c i).comap (ContinuousMap.eval i)) := by
  rw [continuous_iff_coinduced_le]
  exact le_iSup₂_of_le (f := fun (c' : ∀ i, LocalCoordSystem (mk (F i))
      fun (b : ∀ i, Bs i) => mk (E i (b i)))
      (_ : ∀ i, c' i ∈
        LocalCoordSystem.comap (ContinuousMap.eval i) '' linearCoordSystems (F i) (E i)) =>
        TopologicalSpace.coinduced (functorChart (T := T) c') inferInstance)
    (fun i => (c i).comap (ContinuousMap.eval i)) (fun i => ⟨c i, hc i, rfl⟩) le_rfl

/-- The projection `E(T(ξ₁, …, ξ_k)) → B(ξ₁) × ⋯ × B(ξ_k)` is continuous.
Catalogue: ht-con-functor-bundle-construction-over-a-product-of-base-spaces. -/
theorem ExternalFunctorBundle.continuous_proj :
    Continuous (TotalSpace.proj : TotalSpace (FunctorModel T fun i => mk (F i))
      (ExternalFunctorBundle T fun i b => mk (E i b)) → ∀ i, Bs i) :=
  continuous_iSup_dom.2 fun _ => continuous_iSup_dom.2 fun _ =>
    continuous_coinduced_dom.2 (continuous_subtype_val.comp continuous_fst)

/-- Degenerate case `k = 0`: the base `∏_{i ∈ ∅} Bs i` is a point and the fibre over it is
`T()`, the value of `T` on the empty family.
Catalogue: ht-con-functor-bundle-construction-over-a-product-of-base-spaces. -/
theorem ExternalFunctorBundle.subsingleton_and_eq_obj_finZeroElim
    (T : (Fin 0 → RealIsoCat.{u}) ⥤ RealIsoCat.{u}) {Bs : Fin 0 → Type v}
    (ξ : ∀ i, Bs i → RealIsoCat.{u}) (b : ∀ i, Bs i) :
    Subsingleton (∀ i, Bs i) ∧ ExternalFunctorBundle T ξ b = (T.obj finZeroElim).of := by
  refine ⟨⟨fun _ _ => funext fun i => i.elim0⟩, ?_⟩
  have h : (fun i => ξ i (b i)) = finZeroElim := funext fun i => i.elim0
  exact congrArg (fun X => ((T.obj X).of : Type u)) h

/-- Fibre identification for `k = 1` and `T` the identity functor: the fibre of `T(ξ)` over
`b : Fin 1 → B` is `F_{b₁}(ξ)`.
Catalogue: ht-con-functor-bundle-construction-over-a-product-of-base-spaces. -/
theorem ExternalFunctorBundle.eq_of_eval_zero {B : Type v} (ξ : B → RealIsoCat.{u})
    (b : Fin 1 → B) :
    ExternalFunctorBundle (Pi.eval (fun _ : Fin 1 => RealIsoCat.{u}) 0) (fun _ => ξ) b =
      (ξ (b 0)).of :=
  rfl

/-- For `k = 1` and `T` the identity functor, `T(g)` is `g`: it covers `ḡ` and carries the fibre
over `b` by `g_{b₁}`.
Catalogue: ht-con-functor-bundle-construction-over-a-product-of-base-spaces. -/
theorem ExternalFunctorBundle.map_eval_zero {B B' : Type v} [TopologicalSpace B]
    [TopologicalSpace B'] {F₁ F₂ : Type u} [AddCommGroup F₁] [Module ℝ F₁]
    [FiniteDimensional ℝ F₁] [AddCommGroup F₂] [Module ℝ F₂] [FiniteDimensional ℝ F₂]
    {E₁ : B → Type u} {E₂ : B' → Type u} [∀ b, AddCommGroup (E₁ b)] [∀ b, Module ℝ (E₁ b)]
    [∀ b, FiniteDimensional ℝ (E₁ b)] [∀ b, AddCommGroup (E₂ b)] [∀ b, Module ℝ (E₂ b)]
    [∀ b, FiniteDimensional ℝ (E₂ b)] [TopologicalSpace (TotalSpace F₁ E₁)]
    [TopologicalSpace (TotalSpace F₂ E₂)] (g : BundleMap ℝ F₁ E₁ F₂ E₂) (b : Fin 1 → B)
    (v : E₁ (b 0)) :
    ExternalFunctorBundle.map (Pi.eval (fun _ : Fin 1 => RealIsoCat.{u}) 0) (F := fun _ => F₁)
        (E := fun _ => E₁) (F' := fun _ => F₂) (E' := fun _ => E₂) (fun _ => g) ⟨b, v⟩ =
      ⟨fun i => g.baseMap (b i), g.fiberEquiv (b 0) v⟩ :=
  rfl

end ExternalFunctorBundle

section CharacteristicClass

universe w

/-- The identity bundle map `γⁿ → γⁿ` of the universal bundle over `G_n(ℝ^∞)`. -/
def tautologicalId (n : ℕ) :
    BundleMap ℝ (EuclideanSpace ℝ (Fin n)) (Grassmannian.Tautological ℝ RealInfinity n)
      (EuclideanSpace ℝ (Fin n)) (Grassmannian.Tautological ℝ RealInfinity n) where
  baseMap := id
  fiberEquiv _ := LinearEquiv.refl ℝ _
  continuous_toFun := continuous_id.congr fun _ => rfl

/-- The composite `g ∘ f` of bundle maps. -/
def compBundleMap {B₁ B₂ B₃ F₁ F₂ F₃ : Type*} {E₁ : B₁ → Type*} {E₂ : B₂ → Type*}
    {E₃ : B₃ → Type*} [∀ b, AddCommGroup (E₁ b)] [∀ b, Module ℝ (E₁ b)] [∀ b, AddCommGroup (E₂ b)]
    [∀ b, Module ℝ (E₂ b)] [∀ b, AddCommGroup (E₃ b)] [∀ b, Module ℝ (E₃ b)]
    [TopologicalSpace (TotalSpace F₁ E₁)] [TopologicalSpace (TotalSpace F₂ E₂)]
    [TopologicalSpace (TotalSpace F₃ E₃)] (g : BundleMap ℝ F₂ E₂ F₃ E₃)
    (f : BundleMap ℝ F₁ E₁ F₂ E₂) : BundleMap ℝ F₁ E₁ F₃ E₃ where
  baseMap := g.baseMap ∘ f.baseMap
  fiberEquiv b := (f.fiberEquiv b).trans (g.fiberEquiv (f.baseMap b))
  continuous_toFun := g.continuous_toFun.comp f.continuous_toFun

/-- `c(γⁿ) = c` — the characteristic class of the universal bundle determined by
`c ∈ H(G_n(ℝ^∞))`, along the identity bundle map (whose base map is the identity), is `c`.
Catalogue: ht-def-characteristic-class-of-a-vector-bundle. -/
theorem characteristicClass_tautologicalId (H : TopCat.{0}ᵒᵖ ⥤ AddCommGrpCat.{w}) (n : ℕ)
    (c : H.obj (op (TopCat.of (Grassmannian ℝ RealInfinity n)))) :
    characteristicClass H c (tautologicalId n) continuous_id = c := by
  change (H.map (𝟙 (TopCat.of (Grassmannian ℝ RealInfinity n))).op).hom c = c
  rw [op_id, H.map_id]
  rfl

/-- Naturality: for bundle maps `f : η → ξ` and `g : ξ → γⁿ`, `c(η)` along `g ∘ f` is `f̄*(c(ξ))`.
Catalogue: ht-def-characteristic-class-of-a-vector-bundle. -/
theorem characteristicClass_comp (H : TopCat.{0}ᵒᵖ ⥤ AddCommGrpCat.{w}) {n : ℕ}
    (c : H.obj (op (TopCat.of (Grassmannian ℝ RealInfinity n)))) {B₁ B₂ : Type}
    [TopologicalSpace B₁] [TopologicalSpace B₂] {F₁ F₂ : Type*} {E₁ : B₁ → Type*}
    {E₂ : B₂ → Type*} [∀ b, AddCommGroup (E₁ b)] [∀ b, Module ℝ (E₁ b)]
    [∀ b, AddCommGroup (E₂ b)] [∀ b, Module ℝ (E₂ b)] [TopologicalSpace (TotalSpace F₁ E₁)]
    [TopologicalSpace (TotalSpace F₂ E₂)] (f : BundleMap ℝ F₁ E₁ F₂ E₂)
    (hf : Continuous f.baseMap)
    (g : BundleMap ℝ F₂ E₂ (EuclideanSpace ℝ (Fin n)) (Grassmannian.Tautological ℝ RealInfinity n))
    (hg : Continuous g.baseMap) :
    characteristicClass H c (compBundleMap g f) (hg.comp hf) =
      (H.map (TopCat.ofHom ⟨f.baseMap, hf⟩).op).hom (characteristicClass H c g hg) := by
  have e : TopCat.ofHom (⟨(compBundleMap g f).baseMap, hg.comp hf⟩ : C(B₁, _)) =
      TopCat.ofHom ⟨f.baseMap, hf⟩ ≫ TopCat.ofHom ⟨g.baseMap, hg⟩ := rfl
  simp only [characteristicClass, e, op_comp, Functor.map_comp]
  rfl

end CharacteristicClass

end Bundle

