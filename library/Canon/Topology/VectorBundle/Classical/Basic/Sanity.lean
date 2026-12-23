import Canon.Topology.VectorBundle.Classical.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.Complex.Isometry

open Bundle Set Filter Topology Module

noncomputable section

namespace Bundle

/-- The sign step function `ℝ → ℝ`, `1` on `[0, ∞)` and `-1` on `(-∞, 0)`, is not
continuous (its limit from the left at `0` is `-1`). -/
theorem not_continuous_signStep' :
    ¬ Continuous fun b : ℝ => if 0 ≤ b then (1 : ℝ) else -1 := by
  intro h
  have h1 := (h.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Iio 0))
  have h2 : Tendsto (fun b : ℝ => if 0 ≤ b then (1 : ℝ) else -1) (𝓝[<] 0) (𝓝 (-1)) :=
    tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun x (hx : x < 0) => by
      simp only [not_le.mpr hx, if_false])
  have := tendsto_nhds_unique h1 h2
  simp only [le_refl, if_true] at this
  linarith

/-- Constant gluing functions equal to the identity reconstruct the trivial bundle: the
total space of `trivialVectorBundleCore` is homeomorphic to `B × F` by `⟨b, v⟩ ↦ (b, v)`.
Catalogue: ht-con-transition-functions-cocycle-construction-of-a-vector-bundle. -/
theorem trivialVectorBundleCore_totalSpace_homeomorph (B F : Type*) [TopologicalSpace B]
    [NormedAddCommGroup F] [NormedSpace ℝ F] :
    ∃ h : (trivialVectorBundleCore ℝ B F Unit).TotalSpace ≃ₜ B × F,
      ∀ p, h p = (p.proj, p.snd) := by
  set Z := trivialVectorBundleCore ℝ B F Unit
  have hs : (Z.localTriv ()).source = univ := by
    ext p; exact iff_of_true ((Z.mem_localTriv_source () p).2 (mem_univ _)) (mem_univ _)
  have ht : (Z.localTriv ()).target = univ := by
    ext p
    exact iff_of_true ((Z.mem_localTriv_target () p).2 ((Z.baseSet_at ()).symm ▸ mem_univ _))
      (mem_univ _)
  refine ⟨(Z.localTriv ()).toOpenPartialHomeomorph.toHomeomorphOfSourceEqUnivTargetEqUniv hs ht,
    fun p => ?_⟩
  simp only [OpenPartialHomeomorph.toHomeomorphOfSourceEqUnivTargetEqUniv_apply,
    Trivialization.coe_coe, VectorBundleCore.localTriv_apply]
  rfl

/-- The bundle reconstructed from a cocycle has the given gluing functions as its transition
functions: on `baseSet i ∩ baseSet j` the coordinate change from the local trivialization
`Z.localTriv i` to `Z.localTriv j` is `Z.coordChange i j`.
Catalogue: ht-con-transition-functions-cocycle-construction-of-a-vector-bundle. -/
theorem coordChangeL_localTriv_eq_coordChange {ι B F : Type*} [TopologicalSpace B]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (Z : VectorBundleCore ℝ B F ι) (i j : ι) (b : B)
    (hi : b ∈ Z.baseSet i) (hj : b ∈ Z.baseSet j) (v : F) :
    (Z.localTriv i).coordChangeL ℝ (Z.localTriv j) b v = Z.coordChange i j b v :=
  Z.localTriv_coordChange_eq (i := i) (j := j) ⟨hi, hj⟩ v

/-- Isomorphism of vector bundles is reflexive: the identity of each fibre is an isomorphism
`E ≈ E`, for any topologised family.
Catalogue: ht-def-vector-bundle-isomorphism. -/
theorem VectorBundleIso.nonempty_refl (R B F : Type*) (E : B → Type*) [Semiring R]
    [∀ b, AddCommMonoid (E b)] [∀ b, Module R (E b)] [TopologicalSpace (TotalSpace F E)] :
    Nonempty (VectorBundleIso R F E F E) :=
  ⟨{ fiberEquiv := fun b => LinearEquiv.refl R (E b)
     continuous_toFun := continuous_id
     continuous_invFun := continuous_id }⟩

/-- The bundle glued from the identity cocycle is isomorphic to the product bundle `B × F`: the
identity of each fibre `F` is an isomorphism between two differently topologised total spaces.
Catalogue: ht-def-vector-bundle-isomorphism. -/
theorem nonempty_vectorBundleIso_trivialVectorBundleCore (B F : Type*) [TopologicalSpace B]
    [NormedAddCommGroup F] [NormedSpace ℝ F] :
    Nonempty (VectorBundleIso ℝ F (trivialVectorBundleCore ℝ B F Unit).Fiber F (Trivial B F)) := by
  obtain ⟨h, hh⟩ := trivialVectorBundleCore_totalSpace_homeomorph B F
  have hs : ∀ p : B × F, h.symm p = ⟨p.1, p.2⟩ := fun p =>
    h.symm_apply_eq.2 (hh ⟨p.1, p.2⟩).symm
  refine ⟨{ fiberEquiv := fun b => LinearEquiv.refl ℝ F
            continuous_toFun := ?_
            continuous_invFun := ?_ }⟩
  · convert (Trivial.homeomorphProd B F).symm.continuous.comp h.continuous using 1
    funext p
    rw [Function.comp_apply, hh]
    rfl
  · convert h.symm.continuous.comp (Trivial.homeomorphProd B F).continuous using 1
    funext p
    rw [Function.comp_apply, hs]
    rfl

/-- Isomorphism of vector bundles is symmetric, for arbitrary topologised families: the inverse
fibre maps form an isomorphism `E₂ ≈ E₁`.
Catalogue: ht-def-vector-bundle-isomorphism. -/
theorem VectorBundleIso.nonempty_symm {R B F₁ F₂ : Type*} {E₁ E₂ : B → Type*}
    [Semiring R] [∀ b, AddCommMonoid (E₁ b)] [∀ b, Module R (E₁ b)] [∀ b, AddCommMonoid (E₂ b)]
    [∀ b, Module R (E₂ b)] [TopologicalSpace (TotalSpace F₁ E₁)]
    [TopologicalSpace (TotalSpace F₂ E₂)] (h : Nonempty (VectorBundleIso R F₁ E₁ F₂ E₂)) :
    Nonempty (VectorBundleIso R F₂ E₂ F₁ E₁) := by
  obtain ⟨e⟩ := h
  exact ⟨{ fiberEquiv := fun b => (e.fiberEquiv b).symm
           continuous_toFun := e.continuous_invFun
           continuous_invFun := by
             simp only [LinearEquiv.symm_symm]
             exact e.continuous_toFun }⟩

/-- Over a point, the trivial line bundle `ε¹` and the zero bundle `ε⁰` are not isomorphic.
Catalogue: ht-def-vector-bundle-isomorphism. -/
theorem not_nonempty_vectorBundleIso_trivialOfRank_one_zero :
    ¬ Nonempty (VectorBundleIso ℝ (EuclideanSpace ℝ (Fin 1)) (TrivialOfRank ℝ Unit 1)
      (EuclideanSpace ℝ (Fin 0)) (TrivialOfRank ℝ Unit 0)) := by
  rintro ⟨e⟩
  have h1 : (e.fiberEquiv () (EuclideanSpace.single 0 1) : EuclideanSpace ℝ (Fin 0)) =
      e.fiberEquiv () 0 := Subsingleton.elim _ _
  have h2 := (e.fiberEquiv ()).injective h1
  have h3 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) => v 0) h2
  simp only [PiLp.single_apply, if_true, PiLp.zero_apply, one_ne_zero] at h3

/-- Test (zero section): a vector bundle isomorphism carries the zero section onto the zero
section, `h (0_b) = 0_b`.
Catalogue: ht-def-zero-section. -/
theorem VectorBundleIso.toFun_zeroSection {R B F₁ F₂ : Type*} {E₁ E₂ : B → Type*}
    [Semiring R] [∀ b, AddCommMonoid (E₁ b)] [∀ b, Module R (E₁ b)] [∀ b, AddCommMonoid (E₂ b)]
    [∀ b, Module R (E₂ b)] [TopologicalSpace (TotalSpace F₁ E₁)]
    [TopologicalSpace (TotalSpace F₂ E₂)] (e : VectorBundleIso R F₁ E₁ F₂ E₂) (b : B) :
    e.toFun (zeroSection F₁ E₁ b) = zeroSection F₂ E₂ b := by
  simp only [VectorBundleIso.toFun, zeroSection]
  exact congrArg (TotalSpace.mk' F₂ b) (e.fiberEquiv b).map_zero

/-- The total map of a vector bundle isomorphism, as a homeomorphism of total spaces. -/
def VectorBundleIso.toHomeomorph' {R B F₁ F₂ : Type*} {E₁ E₂ : B → Type*} [Semiring R]
    [∀ b, AddCommMonoid (E₁ b)] [∀ b, Module R (E₁ b)] [∀ b, AddCommMonoid (E₂ b)]
    [∀ b, Module R (E₂ b)] [TopologicalSpace (TotalSpace F₁ E₁)]
    [TopologicalSpace (TotalSpace F₂ E₂)] (e : VectorBundleIso R F₁ E₁ F₂ E₂) :
    TotalSpace F₁ E₁ ≃ₜ TotalSpace F₂ E₂ where
  toFun := e.toFun
  invFun x := TotalSpace.mk' F₁ x.proj ((e.fiberEquiv x.proj).symm x.snd)
  left_inv := by
    rintro ⟨b, v⟩
    exact congrArg (TotalSpace.mk' F₁ b) ((e.fiberEquiv b).symm_apply_apply v)
  right_inv := by
    rintro ⟨b, v⟩
    exact congrArg (TotalSpace.mk' F₂ b) ((e.fiberEquiv b).apply_symm_apply v)
  continuous_toFun := e.continuous_toFun
  continuous_invFun := e.continuous_invFun

/-- The form of the definition in the sources: bundles are isomorphic exactly when some
homeomorphism of the total spaces carries each fibre onto the fibre over the same point by a
linear isomorphism.
Catalogue: ht-def-vector-bundle-isomorphism. -/
theorem VectorBundleIso.nonempty_iff_exists_homeomorph {R B F₁ F₂ : Type*} {E₁ E₂ : B → Type*}
    [Semiring R] [∀ b, AddCommMonoid (E₁ b)] [∀ b, Module R (E₁ b)] [∀ b, AddCommMonoid (E₂ b)]
    [∀ b, Module R (E₂ b)] [TopologicalSpace (TotalSpace F₁ E₁)]
    [TopologicalSpace (TotalSpace F₂ E₂)] :
    Nonempty (VectorBundleIso R F₁ E₁ F₂ E₂) ↔
      ∃ (h : TotalSpace F₁ E₁ ≃ₜ TotalSpace F₂ E₂) (l : ∀ b, E₁ b ≃ₗ[R] E₂ b),
        ∀ b v, h ⟨b, v⟩ = ⟨b, l b v⟩ := by
  refine ⟨fun ⟨e⟩ => ⟨e.toHomeomorph', e.fiberEquiv, fun _ _ => rfl⟩, fun ⟨h, l, hl⟩ => ?_⟩
  refine ⟨⟨l, ?_, ?_⟩⟩
  · convert h.continuous using 1
    exact funext fun x => (hl x.proj x.snd).symm
  · convert h.symm.continuous using 1
    funext x
    apply h.injective
    rw [h.apply_symm_apply, hl, LinearEquiv.apply_symm_apply]

/-- A point of the total space lies on the zero section iff its fibre coordinate is `0`.
-/
theorem mem_range_zeroSection_iff' {B F : Type*} {E : B → Type*} [∀ b, Zero (E b)]
    (x : TotalSpace F E) : x ∈ range (zeroSection F E) ↔ x.snd = 0 := by
  obtain ⟨b, v⟩ := x
  constructor
  · rintro ⟨c, hc⟩
    simp only [zeroSection, TotalSpace.mk.injEq] at hc
    obtain ⟨rfl, h⟩ := hc
    exact (eq_of_heq h).symm
  · intro h
    change v = 0 at h
    subst h
    exact ⟨b, rfl⟩

/-- Test (zero section): isomorphic bundles have homeomorphic zero-section complements
`E₁ ∖ 0(B) ≅ E₂ ∖ 0(B)` (so the Möbius bundle, whose complement is connected, is not isomorphic
to the product `S¹ × ℝ`, whose complement is not).
Catalogue: ht-def-zero-section. -/
theorem VectorBundleIso.nonempty_homeomorph_compl_range_zeroSection {R B F₁ F₂ : Type*}
    {E₁ E₂ : B → Type*} [Semiring R]
    [∀ b, AddCommMonoid (E₁ b)] [∀ b, Module R (E₁ b)] [∀ b, AddCommMonoid (E₂ b)]
    [∀ b, Module R (E₂ b)] [TopologicalSpace (TotalSpace F₁ E₁)]
    [TopologicalSpace (TotalSpace F₂ E₂)] (h : Nonempty (VectorBundleIso R F₁ E₁ F₂ E₂)) :
    Nonempty (↥(range (zeroSection F₁ E₁))ᶜ ≃ₜ ↥(range (zeroSection F₂ E₂))ᶜ) := by
  obtain ⟨e⟩ := h
  refine ⟨e.toHomeomorph'.subtype fun x => ?_⟩
  simp only [mem_compl_iff, mem_range_zeroSection_iff']
  exact not_congr (e.fiberEquiv x.proj).map_eq_zero_iff.symm

/-- The fibres of the complex `εⁿ` have complex dimension `n`.
Catalogue: ht-not-notation-for-the-trivial-n-dimensional-vector-bundle. -/
theorem finrank_trivialOfRank_complex (X : Type*) (n : ℕ) (x : X) :
    finrank ℂ (TrivialOfRank ℂ X n x) = n :=
  finrank_euclideanSpace_fin

/-- `ε⁰` is the zero bundle: each of its fibres has a single point.
Catalogue: ht-not-notation-for-the-trivial-n-dimensional-vector-bundle. -/
theorem subsingleton_trivialOfRank_zero (X : Type*) (x : X) :
    Subsingleton (TrivialOfRank ℂ X 0 x) :=
  inferInstanceAs (Subsingleton (EuclideanSpace ℂ (Fin 0)))

/-- Over `ℝ`, `εⁿ` is the library's standard trivial bundle `ε^n_B = B × ℝⁿ`, and the complex
`εⁿ` is a complex vector bundle with model fibre `ℂⁿ`.
Catalogue: ht-not-notation-for-the-trivial-n-dimensional-vector-bundle. -/
theorem trivialOfRank_real_eq_and_vectorBundle (X : Type*) [TopologicalSpace X] (n : ℕ) :
    TrivialOfRank ℝ X n = EuclideanTrivial X n ∧
      VectorBundle ℂ (EuclideanSpace ℂ (Fin n)) (TrivialOfRank ℂ X n) :=
  ⟨rfl, inferInstance⟩

/-- The zero section `b ↦ 0 ∈ E b` of a vector bundle is a section of its projection.
Catalogue: ht-def-section-of-a-vector-bundle. -/
theorem exists_continuousSection_zero {B F : Type*} {E : B → Type*} [TopologicalSpace B]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace (TotalSpace F E)]
    [∀ b, AddCommMonoid (E b)] [∀ b, Module ℝ (E b)] [∀ b, TopologicalSpace (E b)]
    [FiberBundle F E] [VectorBundle ℝ F E] :
    ∃ s : ContinuousSection (TotalSpace.proj : TotalSpace F E → B),
      ∀ b, s b = zeroSection F E b :=
  ⟨⟨⟨zeroSection F E, Trivialization.continuous_zeroSection ℝ⟩, fun _ => rfl⟩, fun _ => rfl⟩

/-- Sections of the trivial bundle `B × F` are exactly the continuous maps `B → F`.
Catalogue: ht-def-section-of-a-vector-bundle. -/
theorem exists_continuousSection_trivial_iff {B F : Type*} [TopologicalSpace B]
    [TopologicalSpace F] (s : B → F) :
    (∃ σ : ContinuousSection (TotalSpace.proj : TotalSpace F (Trivial B F) → B),
      ∀ b, (σ b).snd = s b) ↔ Continuous s := by
  constructor
  · rintro ⟨σ, hσ⟩
    rw [show s = fun b => (σ b).snd from funext fun b => (hσ b).symm]
    exact continuous_snd.comp ((Trivial.homeomorphProd B F).continuous.comp σ.continuous)
  · intro hs
    exact ⟨⟨⟨fun b => ⟨b, s b⟩,
      (Trivial.homeomorphProd B F).symm.continuous.comp (continuous_id.prodMk hs)⟩,
      fun _ => rfl⟩, fun _ => rfl⟩

/-- Non-instance: the sign step `b ↦ ±1` is a choice of vector in each fibre of `ℝ × ℝ → ℝ`
but not a section (it is discontinuous at `0`).
Catalogue: ht-def-section-of-a-vector-bundle. -/
theorem not_exists_continuousSection_signStep :
    ¬ ∃ σ : ContinuousSection (TotalSpace.proj : TotalSpace ℝ (Trivial ℝ ℝ) → ℝ),
      ∀ b, (σ b).snd = if 0 ≤ b then (1 : ℝ) else -1 := by
  rintro ⟨σ, hσ⟩
  apply not_continuous_signStep'
  rw [show (fun b : ℝ => if 0 ≤ b then (1 : ℝ) else -1) = fun b => (σ b).snd from
    funext fun b => (hσ b).symm]
  exact continuous_snd.comp ((Trivial.homeomorphProd ℝ ℝ).continuous.comp σ.continuous)

/-- The fibre subspaces of `ℝ × ℝ → ℝ` that are `0` for `b ≤ 0` and all of `ℝ` for `b > 0`. -/
def jumpSubspaces (b : ℝ) : Submodule ℝ (Trivial ℝ ℝ b) := if 0 < b then ⊤ else ⊥

/-- Non-instance: subspaces whose dimension jumps from `0` to `1` at `b = 0` do not form a
vector subbundle of `ℝ × ℝ`, whatever the model fibre.
Catalogue: ht-def-vector-subbundle. -/
theorem not_isVectorSubbundle_jumpSubspaces (F₀ : Type*) [NormedAddCommGroup F₀]
    [NormedSpace ℝ F₀] : ¬ IsVectorSubbundle ℝ ℝ F₀ jumpSubspaces := by
  rintro ⟨_, _⟩
  set e := trivializationAt F₀ (VectorSubbundle.Fiber ℝ jumpSubspaces) 0
  have h0 : (0 : ℝ) ∈ e.baseSet := mem_baseSet_trivializationAt _ _ 0
  have hF : ∀ y : F₀, y = 0 := by
    intro y
    have hz : (e.linearEquivAt ℝ 0 h0).symm y = 0 := by
      have hm := ((e.linearEquivAt ℝ 0 h0).symm y : jumpSubspaces 0).2
      simp only [jumpSubspaces, lt_irrefl, if_false, Submodule.mem_bot] at hm
      exact Subtype.ext hm
    calc y = e.linearEquivAt ℝ 0 h0 ((e.linearEquivAt ℝ 0 h0).symm y) :=
          ((e.linearEquivAt ℝ 0 h0).apply_symm_apply y).symm
      _ = 0 := by rw [hz, map_zero]
  have hev : ∀ᶠ x in 𝓝 (0 : ℝ), x ∈ e.baseSet := e.open_baseSet.mem_nhds h0
  obtain ⟨b, hb, hpos⟩ := ((hev.filter_mono (nhdsWithin_le_nhds (s := Ioi 0))).and
    (self_mem_nhdsWithin : ∀ᶠ x in 𝓝[Ioi 0] (0 : ℝ), x ∈ Ioi 0)).exists
  let v : VectorSubbundle.Fiber ℝ jumpSubspaces b :=
    (⟨(1 : ℝ), by
      simp only [jumpSubspaces, show (0 : ℝ) < b from hpos, if_true, Submodule.mem_top]⟩ :
      jumpSubspaces b)
  have hv : v ≠ 0 := fun h => one_ne_zero (congrArg Subtype.val h : (1 : ℝ) = 0)
  exact hv ((e.linearEquivAt ℝ b hb).injective ((hF _).trans (map_zero _).symm))

/-- Degenerate case: over the empty base every family of fibre subspaces is a vector subbundle.
Catalogue: ht-def-vector-subbundle. -/
theorem isVectorSubbundle_of_isEmpty (S : ∀ b, Submodule ℝ (Trivial Empty ℝ b)) :
    IsVectorSubbundle ℝ ℝ ℝ S := by
  let fb : FiberBundle ℝ (VectorSubbundle.Fiber ℝ S) :=
    { totalSpaceMk_isInducing' := fun b => b.elim
      trivializationAtlas' := ∅
      trivializationAt' := fun b => b.elim
      mem_baseSet_trivializationAt' := fun b => b.elim
      trivialization_mem_atlas' := fun b => b.elim }
  exact ⟨fb,
    { trivialization_linear' := fun e he => (notMem_empty e he.out).elim,
      continuousOn_coordChange' := fun e _ he _ => (notMem_empty e he.out).elim }⟩

section TopSubbundle

variable (B F : Type*) [TopologicalSpace B] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The subbundle of `B × F` made of the whole fibres is homeomorphic to `B × F`, by
`⟨b, v⟩ ↦ (b, v)` (its topology is the subspace topology of `B × F`). -/
def topSubbundleHomeomorph :
    TotalSpace F (VectorSubbundle.Fiber F fun b => (⊤ : Submodule ℝ (Trivial B F b))) ≃ₜ
      B × F where
  toFun x := (x.proj, (x.snd : (⊤ : Submodule ℝ F)).1)
  invFun p := ⟨p.1, (⟨p.2, Submodule.mem_top⟩ : (⊤ : Submodule ℝ F))⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (Trivial.homeomorphProd B F).continuous.comp
    (continuous_induced_dom (f := VectorSubbundle.inclusion (F₀ := F)))
  continuous_invFun := (continuous_induced_rng (f := VectorSubbundle.inclusion (F₀ := F))).2
    (Trivial.homeomorphProd B F).symm.continuous

/-- The global trivialization of the whole-fibre subbundle of `B × F`. -/
def topSubbundleTriv :
    Trivialization F
      (π F (VectorSubbundle.Fiber F fun b => (⊤ : Submodule ℝ (Trivial B F b)))) where
  toOpenPartialHomeomorph := (topSubbundleHomeomorph B F).toOpenPartialHomeomorph
  baseSet := univ
  open_baseSet := isOpen_univ
  source_eq := rfl
  target_eq := univ_prod_univ.symm
  proj_toFun _ _ := rfl

/-- The global trivialization of the whole-fibre subbundle is linear on fibres. -/
instance : (topSubbundleTriv B F).IsLinear ℝ where
  linear _ _ := ⟨fun _ _ => rfl, fun _ _ => rfl⟩

/-- Over any base (nonempty allowed), the whole fibres `S b = F` of the product `B × F` form a
vector subbundle with model fibre `F`: the subspace topology on `E₀` admits a linear atlas.
Catalogue: ht-def-vector-subbundle. -/
theorem isVectorSubbundle_top_trivial :
    IsVectorSubbundle ℝ F F fun b => (⊤ : Submodule ℝ (Trivial B F b)) := by
  let fb : FiberBundle F
      (VectorSubbundle.Fiber F fun b => (⊤ : Submodule ℝ (Trivial B F b))) :=
    { trivializationAtlas' := {topSubbundleTriv B F}
      trivializationAt' := fun _ => topSubbundleTriv B F
      mem_baseSet_trivializationAt' := mem_univ
      trivialization_mem_atlas' := fun _ => mem_singleton _
      totalSpaceMk_isInducing' := fun b => (topSubbundleHomeomorph B F).symm.isInducing.comp
        (isInducing_const_prod.2 IsInducing.subtypeVal) }
  refine ⟨fb, { trivialization_linear' := ?_, continuousOn_coordChange' := ?_ }⟩
  · intro e he
    obtain rfl : e = topSubbundleTriv B F := he.out
    infer_instance
  · intro e e' he he'
    obtain rfl : e = topSubbundleTriv B F := he.out
    obtain rfl : e' = topSubbundleTriv B F := he'.out
    have : ∀ b, (topSubbundleTriv B F).coordChangeL ℝ (topSubbundleTriv B F) b =
        ContinuousLinearEquiv.refl ℝ F := fun b => by
      ext v
      rw [Trivialization.coordChangeL_apply']
      exacts [rfl, ⟨mem_univ _, mem_univ _⟩]
    simp only [this]
    exact continuous_const.continuousOn

end TopSubbundle

/-- The trivialization of `B × F` read at any point is the identity of `F`. -/
theorem linearEquivAt_trivializationAt_trivial {B F : Type*} [TopologicalSpace B]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (b₀ b : B)
    (hb : b ∈ (trivializationAt F (Trivial B F) b₀).baseSet) :
    (trivializationAt F (Trivial B F) b₀).linearEquivAt ℝ b hb = LinearEquiv.refl ℝ F :=
  LinearEquiv.ext fun _ => rfl

/-- A trivial bundle `B × F` (for `F = ℝ`, the annulus over `S¹`) is orientable.
Catalogue: ht-def-orientability-of-a-vector-bundle. -/
theorem orientable_trivial (B F : Type*) [TopologicalSpace B] [NormedAddCommGroup F]
    [NormedSpace ℝ F] [FiniteDimensional ℝ F] : Orientable F (Trivial B F) :=
  ⟨{ orientation := fun _ => (Module.finBasis ℝ F).orientation
     coherent := fun _ => Eventually.of_forall fun b =>
       ⟨mem_univ b,
         congrArg (fun f => Orientation.map _ f _) (LinearEquiv.ext fun _ => rfl)⟩ }⟩

/-- The orientation of the fibres of `ℝ × ℝ → ℝ` that is standard for `b ≤ 0` and reversed for
`b > 0`. -/
def flipOrientation (b : ℝ) : Orientation ℝ (Trivial ℝ ℝ b) (Fin (finrank ℝ ℝ)) :=
  if 0 < b then -(Module.finBasis ℝ ℝ).orientation else (Module.finBasis ℝ ℝ).orientation

/-- Non-instance: orienting the fibres of `ℝ × ℝ → ℝ` positively over `b ≤ 0` and negatively
over `b > 0` is not a coherent orientation.
Catalogue: ht-def-orientability-of-a-vector-bundle. -/
theorem not_exists_coherentOrientation_flip :
    ¬ ∃ c : CoherentOrientation ℝ (Trivial ℝ ℝ), c.orientation = flipOrientation := by
  rintro ⟨c, hc⟩
  obtain ⟨b, ⟨hb, heq⟩, hpos⟩ := (((c.coherent 0).filter_mono
    (nhdsWithin_le_nhds (s := Ioi 0))).and
    (self_mem_nhdsWithin : ∀ᶠ x in 𝓝[Ioi 0] (0 : ℝ), x ∈ Ioi 0)).exists
  rw [linearEquivAt_trivializationAt_trivial _ b hb, linearEquivAt_trivializationAt_trivial 0 0,
    Orientation.map_refl, Equiv.refl_apply, Equiv.refl_apply, hc] at heq
  simp only [flipOrientation, show (0 : ℝ) < b from hpos, lt_irrefl, if_true, if_false] at heq
  exact Module.Ray.ne_neg_self _ heq.symm

/-- A point of `S¹` with imaginary part `0` is `1` or `-1`. -/
theorem Circle.eq_one_or_eq_neg_one_of_im_eq_zero' (z : Circle) (h : (z : ℂ).im = 0) :
    (z : ℂ) = 1 ∨ (z : ℂ) = -1 := by
  have hn := Circle.normSq_coe z
  rw [Complex.normSq_apply, h, mul_zero, add_zero] at hn
  rcases mul_self_eq_one_iff.1 hn with hr | hr
  · exact Or.inl (Complex.ext (by simp [hr]) (by simp [h]))
  · exact Or.inr (Complex.ext (by simp [hr]) (by simp [h]))

/-- The Möbius line bundle over `S¹`, as a cocycle: the charts are `S¹ ∖ {1}` (index `0`) and
`S¹ ∖ {-1}` (index `1`), glued by the transition function `+1` on the upper and `-1` on the
lower half of the overlap; the chart at `1` is the second one, at every other point the first.
Its charts are not all the identity: the chart at `1`, read at a point of the lower half, is
`v ↦ -v`. -/
def mobiusCore : VectorBundleCore ℝ Circle ℝ (Fin 2) where
  baseSet i := if i = 0 then {z | (z : ℂ) ≠ 1} else {z | (z : ℂ) ≠ -1}
  isOpen_baseSet i := by
    split_ifs
    exacts [isOpen_ne_fun continuous_subtype_val continuous_const,
      isOpen_ne_fun continuous_subtype_val continuous_const]
  indexAt z := if (z : ℂ) = 1 then 1 else 0
  mem_baseSet_at z := by
    by_cases h : (z : ℂ) = 1
    · simp [h]; norm_num
    · simp [h]
  coordChange i j z :=
    if i = j ∨ 0 < (z : ℂ).im then ContinuousLinearMap.id ℝ ℝ else -ContinuousLinearMap.id ℝ ℝ
  coordChange_self i z _ v := by simp
  continuousOn_coordChange i j := by
    intro z hz
    refine ContinuousAt.continuousWithinAt ?_
    by_cases hij : i = j
    · simp only [hij, true_or, if_true]
      exact continuousAt_const
    have hz1 : (z : ℂ) ≠ 1 ∧ (z : ℂ) ≠ -1 := by
      obtain ⟨hi, hj⟩ := hz
      fin_cases i <;> fin_cases j <;> simp_all
    have him : (z : ℂ).im ≠ 0 := fun h =>
      (Circle.eq_one_or_eq_neg_one_of_im_eq_zero' z h).elim hz1.1 hz1.2
    have hc : Continuous fun w : Circle => (w : ℂ).im :=
      Complex.continuous_im.comp continuous_subtype_val
    rcases him.lt_or_gt with hneg | hpos
    · refine (continuousAt_const (y := -ContinuousLinearMap.id ℝ ℝ)).congr ?_
      filter_upwards [(isOpen_lt hc continuous_const).mem_nhds hneg] with w hw
      simp [hij, not_lt.2 (le_of_lt (show (w : ℂ).im < 0 from hw))]
    · refine (continuousAt_const (y := ContinuousLinearMap.id ℝ ℝ)).congr ?_
      filter_upwards [(isOpen_lt continuous_const hc).mem_nhds hpos] with w hw
      simp [hij, show 0 < (w : ℂ).im from hw]
  coordChange_comp i j k z _ v := by
    fin_cases i <;> fin_cases j <;> fin_cases k <;> by_cases h : 0 < (z : ℂ).im <;> simp [h]

/-- Every point of `S¹ ∖ {1}` uses the chart `S¹ ∖ {1}`. -/
theorem mobiusCore_indexAt_of_ne {z : Circle} (h : (z : ℂ) ≠ 1) :
    mobiusCore.indexAt z = 0 := by
  simp [mobiusCore, h]

/-- The chart at `b₀`, read at `b`, is the identity of `ℝ` when `b` and `b₀` use the
same chart. -/
theorem mobiusCore_linearEquivAt_of_indexAt_eq {b₀ b : Circle}
    (hb : b ∈ (trivializationAt ℝ mobiusCore.Fiber b₀).baseSet)
    (h : mobiusCore.indexAt b = mobiusCore.indexAt b₀) :
    (trivializationAt ℝ mobiusCore.Fiber b₀).linearEquivAt ℝ b hb = LinearEquiv.refl ℝ ℝ :=
  LinearEquiv.ext fun v => by
    change mobiusCore.coordChange (mobiusCore.indexAt b) (mobiusCore.indexAt b₀) b v = v
    rw [h]
    simp only [mobiusCore, true_or, if_true]
    rfl

/-- The chart at `1`, read at a point of the upper half of `S¹`, is the identity. -/
theorem mobiusCore_linearEquivAt_one_of_im_pos {b : Circle}
    (hb : b ∈ (trivializationAt ℝ mobiusCore.Fiber 1).baseSet) (h : 0 < (b : ℂ).im) :
    (trivializationAt ℝ mobiusCore.Fiber 1).linearEquivAt ℝ b hb = LinearEquiv.refl ℝ ℝ :=
  LinearEquiv.ext fun v => by
    change mobiusCore.coordChange (mobiusCore.indexAt b) (mobiusCore.indexAt 1) b v = v
    simp [mobiusCore, h]
    rfl

/-- The chart at `1`, read at a point of the lower half of `S¹`, is `v ↦ -v`. -/
theorem mobiusCore_linearEquivAt_one_of_im_neg {b : Circle}
    (hb : b ∈ (trivializationAt ℝ mobiusCore.Fiber 1).baseSet) (h : (b : ℂ).im < 0) :
    (trivializationAt ℝ mobiusCore.Fiber 1).linearEquivAt ℝ b hb = LinearEquiv.neg ℝ :=
  LinearEquiv.ext fun v => by
    have h1 : (b : ℂ) ≠ 1 := fun h1 => by simp [h1] at h
    change mobiusCore.coordChange (mobiusCore.indexAt b) (mobiusCore.indexAt 1) b v = -v
    simp [mobiusCore, h1, h.not_gt]
    rfl

/-- The Möbius line bundle over `S¹` is not orientable. A coherent orientation would be
constant on the arc `S¹ ∖ {1}` (read in its chart), and constant near `1` in the chart at `1`;
but that chart agrees with the first on the upper half and reverses it on the lower half.
Catalogue: ht-def-orientability-of-a-vector-bundle. -/
theorem not_orientable_mobius : ¬ Orientable ℝ mobiusCore.Fiber := by
  rintro ⟨c⟩
  set o := c.orientation
  have hr : ∀ x : Orientation ℝ ℝ (Fin (finrank ℝ ℝ)),
      Orientation.map _ (LinearEquiv.refl ℝ ℝ) x = x := fun x => by
    rw [Orientation.map_refl]; rfl
  have hopen : IsOpen {z : Circle | (z : ℂ) ≠ 1} :=
    isOpen_ne_fun continuous_subtype_val continuous_const
  have hloc : ∀ z₀ : Circle, (z₀ : ℂ) ≠ 1 →
      ∀ᶠ z in 𝓝 z₀, (o z : Orientation ℝ ℝ (Fin (finrank ℝ ℝ))) = o z₀ := by
    intro z₀ hz₀
    filter_upwards [c.coherent z₀, hopen.mem_nhds hz₀] with z ⟨hz, heq⟩ hz1
    rw [mobiusCore_linearEquivAt_of_indexAt_eq hz (by
        rw [mobiusCore_indexAt_of_ne hz1, mobiusCore_indexAt_of_ne hz₀]),
      mobiusCore_linearEquivAt_of_indexAt_eq _ rfl] at heq
    exact (hr _).symm.trans (heq.trans (hr _))
  let g : ℝ → Orientation ℝ ℝ (Fin (finrank ℝ ℝ)) := fun t => o (Circle.exp t)
  have hexp_ne : ∀ t ∈ Ioo 0 (2 * Real.pi), (Circle.exp t : ℂ) ≠ 1 := by
    intro t ht h
    have hre := congrArg Complex.re h
    rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Complex.one_re,
      Real.cos_eq_one_iff_of_lt_of_lt (by linarith [ht.1, Real.pi_pos]) ht.2] at hre
    exact ht.1.ne' hre
  have hconst : ∀ t₁ ∈ Ioo 0 (2 * Real.pi), ∀ t₂ ∈ Ioo 0 (2 * Real.pi), g t₁ = g t₂ := by
    let _ : TopologicalSpace (Orientation ℝ ℝ (Fin (finrank ℝ ℝ))) := ⊥
    have : DiscreteTopology (Orientation ℝ ℝ (Fin (finrank ℝ ℝ))) := ⟨rfl⟩
    have hc : ContinuousOn g (Ioo 0 (2 * Real.pi)) := fun t ht =>
      (continuousAt_const.congr (((Circle.exp.continuous.tendsto t).eventually
        (hloc _ (hexp_ne t ht))).mono fun _ hs => hs.symm)).continuousWithinAt
    exact fun t₁ ht₁ t₂ ht₂ => isPreconnected_Ioo.constant hc ht₁ ht₂
  have h1 := c.coherent 1
  have hA := (Circle.exp.continuous.tendsto' 0 1 Circle.exp_zero).eventually h1
  have hB := (Circle.exp.continuous.tendsto' _ 1 Circle.exp_two_pi).eventually h1
  obtain ⟨t₁, ⟨hz₁, heq₁⟩, ht₁⟩ := ((hA.filter_mono (nhdsWithin_le_nhds (s := Ioi 0))).and
    (Ioo_mem_nhdsGT Real.pi_pos)).exists
  obtain ⟨t₂, ⟨hz₂, heq₂⟩, ht₂⟩ := ((hB.filter_mono (nhdsWithin_le_nhds (s := Iio _))).and
    (Ioo_mem_nhdsLT (by linarith [Real.pi_pos] : Real.pi < 2 * Real.pi))).exists
  have him₁ : 0 < (Circle.exp t₁ : ℂ).im := by
    rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_im]
    exact Real.sin_pos_of_pos_of_lt_pi ht₁.1 ht₁.2
  have him₂ : (Circle.exp t₂ : ℂ).im < 0 := by
    rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_im, ← Real.sin_sub_two_pi]
    exact Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [ht₂.2]) (by linarith [ht₂.1])
  rw [mobiusCore_linearEquivAt_one_of_im_pos hz₁ him₁,
    mobiusCore_linearEquivAt_of_indexAt_eq _ rfl] at heq₁
  rw [mobiusCore_linearEquivAt_one_of_im_neg hz₂ him₂,
    mobiusCore_linearEquivAt_of_indexAt_eq _ rfl] at heq₂
  replace heq₁ : g t₁ = o 1 := (hr _).symm.trans (heq₁.trans (hr _))
  replace heq₂ : Orientation.map _ (LinearEquiv.neg ℝ : ℝ ≃ₗ[ℝ] ℝ) (g t₂) = o 1 :=
    heq₂.trans (hr _)
  have h21 : g t₂ = o 1 :=
    (hconst t₂ ⟨by linarith [ht₂.1, Real.pi_pos], ht₂.2⟩ t₁
      ⟨ht₁.1, by linarith [ht₁.2, Real.pi_pos]⟩).trans heq₁
  have hfix : Orientation.map (Fin (finrank ℝ ℝ)) (LinearEquiv.neg ℝ : ℝ ≃ₗ[ℝ] ℝ)
      (o 1 : Orientation ℝ ℝ (Fin (finrank ℝ ℝ))) = o 1 := by
    rw [← h21]
    exact heq₂.trans h21.symm
  have hneg := (Orientation.map_eq_neg_iff_det_neg
    (o 1 : Orientation ℝ ℝ (Fin (finrank ℝ ℝ))) (LinearEquiv.neg ℝ) (Fintype.card_fin _)).2
    ((LinearMap.det_ring _).trans_lt (show -(1 : ℝ) < 0 by norm_num))
  exact Module.Ray.ne_neg_self _ (hneg.symm.trans hfix).symm

end Bundle

open Bundle Filter Topology Set

noncomputable section

namespace HT.Witnesses.Topology.VectorBundle.Classical.Basic

/-- The rotation `(z, v) ↦ (z, z v)` of the trivial complex line bundle `S¹ × ℂ → S¹`, viewed
as a real rank-`2` bundle: a vector bundle automorphism whose fibre map over `z ∈ S¹` is
multiplication by `z`, with inverse multiplication by `z⁻¹`.
Catalogue: ht-def-vector-bundle-isomorphism. -/
def circleRotationIso : VectorBundleIso ℝ ℂ (Trivial Circle ℂ) ℂ (Trivial Circle ℂ) where
  fiberEquiv z := (rotation z).toLinearEquiv
  continuous_toFun := by
    have h : Continuous fun p : Circle × ℂ => (p.1, (p.1 : ℂ) * p.2) :=
      continuous_fst.prodMk ((continuous_subtype_val.comp continuous_fst).mul continuous_snd)
    convert (Trivial.homeomorphProd Circle ℂ).symm.continuous.comp
      (h.comp (Trivial.homeomorphProd Circle ℂ).continuous) using 1
    funext p
    simp [rotation_apply]
    rfl
  continuous_invFun := by
    have h : Continuous fun p : Circle × ℂ => (p.1, ((p.1⁻¹ : Circle) : ℂ) * p.2) :=
      continuous_fst.prodMk ((continuous_subtype_val.comp ((continuous_inv (G := Circle)).comp
        continuous_fst)).mul continuous_snd)
    convert (Trivial.homeomorphProd Circle ℂ).symm.continuous.comp
      (h.comp (Trivial.homeomorphProd Circle ℂ).continuous) using 1
    funext p
    simp [rotation_symm]
    rfl

/-- The fibre map of `circleRotationIso` over `z` is multiplication by `z`. -/
theorem circleRotationIso_fiberEquiv_apply (z : Circle) (v : ℂ) :
    circleRotationIso.fiberEquiv z v = z * v :=
  rotation_apply z v

/-- The standard coherent orientation of the annulus `S¹ × ℝ → S¹`: every fibre `ℝ` gets the
orientation of its standard basis, which the (identity) charts of the trivial bundle preserve.
Catalogue: ht-def-orientability-of-a-vector-bundle. -/
def annulusOrientation : CoherentOrientation ℝ (Trivial Circle ℝ) where
  orientation _ := (Module.finBasis ℝ ℝ).orientation
  coherent _ := Eventually.of_forall fun b =>
    ⟨mem_univ b, congrArg (fun f => Orientation.map _ f _) (LinearEquiv.ext fun _ => rfl)⟩

end HT.Witnesses.Topology.VectorBundle.Classical.Basic

namespace Bundle

/-- In the product bundle `ℝ × ℝ² → ℝ`, take in every fibre the line `S b` spanned by
`e₀ = (1, 0)`. The fibre of the candidate subbundle over `b = 0` is that line, of real
dimension `1`, not the whole fibre `ℝ²` (dimension `2`) nor a point (dimension `0`).
Catalogue: ht-def-vector-subbundle. -/
theorem finrank_vectorSubbundleFiber_span_single :
    Module.finrank ℝ (VectorSubbundle.Fiber (EuclideanSpace ℝ (Fin 2))
      (fun b : ℝ => (ℝ ∙ EuclideanSpace.single (0 : Fin 2) (1 : ℝ) :
        Submodule ℝ (Trivial ℝ (EuclideanSpace ℝ (Fin 2)) b))) 0) = 1 := by
  have hv : (EuclideanSpace.single (0 : Fin 2) (1 : ℝ) : EuclideanSpace ℝ (Fin 2)) ≠ 0 := by
    intro h
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) h
    simp only [PiLp.single_apply, if_true, PiLp.zero_apply, one_ne_zero] at h0
  exact finrank_span_singleton hv

end Bundle

namespace Bundle

open Set Topology

/-- Over the base `ℝ`, the lines `ℝ × 0` in the fibres `ℝ²` of the product bundle form
a vector subbundle with model fibre `ℝ` (rank `1` inside rank `2`), while the subspaces of
`ℝ × ℝ → ℝ` `jumpSubspaces` of this module do not form one with model
fibre `ℝ`. A notion true of every family, or of no proper one,
fails one half.
Catalogue: ht-def-vector-subbundle. -/
theorem isVectorSubbundle_line_and_not_jump :
    IsVectorSubbundle ℝ (EuclideanSpace ℝ (Fin 2)) ℝ (fun b : ℝ =>
      (LinearMap.ker (EuclideanSpace.projₗ (𝕜 := ℝ) (1 : Fin 2)) :
        Submodule ℝ (Trivial ℝ (EuclideanSpace ℝ (Fin 2)) b))) ∧
      ¬ IsVectorSubbundle ℝ ℝ ℝ jumpSubspaces := by
  refine ⟨?_, not_isVectorSubbundle_jumpSubspaces ℝ⟩
  let L : ℝ →L[ℝ] LinearMap.ker (EuclideanSpace.projₗ (𝕜 := ℝ) (1 : Fin 2)) :=
    LinearMap.toContinuousLinearMap
      (LinearMap.codRestrict _ (LinearMap.toSpanSingleton ℝ _ (EuclideanSpace.single 0 1))
        fun t => by
          simp only [Fin.isValue, LinearMap.toSpanSingleton_apply, LinearMap.mem_ker, map_smul,
            PiLp.projₗ_apply, ne_eq, one_ne_zero, not_false_eq_true, PiLp.single_eq_of_ne,
            smul_eq_mul, mul_zero])
  have hL : ∀ v : LinearMap.ker (EuclideanSpace.projₗ (𝕜 := ℝ) (1 : Fin 2)),
      L ((v : EuclideanSpace ℝ (Fin 2)) 0) = v := by
    intro v
    have hv : (v : EuclideanSpace ℝ (Fin 2)) 1 = 0 := v.2
    refine Subtype.ext (PiLp.ext fun i => ?_)
    fin_cases i
    · simp only [Fin.isValue, L, LinearMap.coe_toContinuousLinearMap',
        LinearMap.codRestrict_apply, LinearMap.toSpanSingleton_apply, Fin.zero_eta,
        PiLp.smul_apply, PiLp.single_eq_same, smul_eq_mul, mul_one]
    · simp only [Fin.isValue, L, LinearMap.coe_toContinuousLinearMap',
        LinearMap.codRestrict_apply, LinearMap.toSpanSingleton_apply, Fin.mk_one,
        PiLp.smul_apply, ne_eq, one_ne_zero, not_false_eq_true, PiLp.single_eq_of_ne,
        smul_eq_mul, mul_zero, hv]
  let H : TotalSpace ℝ (VectorSubbundle.Fiber (EuclideanSpace ℝ (Fin 2)) fun b =>
      (LinearMap.ker (EuclideanSpace.projₗ (𝕜 := ℝ) (1 : Fin 2)) :
        Submodule ℝ (Trivial ℝ (EuclideanSpace ℝ (Fin 2)) b))) ≃ₜ ℝ × ℝ :=
    { toFun := fun x =>
        (x.proj, (x.snd : LinearMap.ker (EuclideanSpace.projₗ (𝕜 := ℝ) (1 : Fin 2))).1 0)
      invFun := fun p => ⟨p.1, L p.2⟩
      left_inv := fun x => congrArg (TotalSpace.mk' ℝ x.proj) (hL x.snd)
      right_inv := fun p => Prod.ext rfl (by
        simp only [Fin.isValue, L, LinearMap.coe_toContinuousLinearMap',
          LinearMap.codRestrict_apply, LinearMap.toSpanSingleton_apply, PiLp.smul_apply,
          PiLp.single_eq_same, smul_eq_mul, mul_one])
      continuous_toFun := by
        have h : Continuous fun p : ℝ × EuclideanSpace ℝ (Fin 2) => (p.1, p.2 0) :=
          continuous_fst.prodMk ((PiLp.continuous_apply 2 _ 0).comp continuous_snd)
        exact h.comp ((Trivial.homeomorphProd ℝ (EuclideanSpace ℝ (Fin 2))).continuous.comp
          (continuous_induced_dom (f := VectorSubbundle.inclusion (F₀ := ℝ))))
      continuous_invFun := by
        have h : Continuous fun p : ℝ × ℝ =>
            (p.1, ((L p.2 : LinearMap.ker
              (EuclideanSpace.projₗ (𝕜 := ℝ) (1 : Fin 2))) : EuclideanSpace ℝ (Fin 2))) :=
          continuous_fst.prodMk (continuous_subtype_val.comp (L.continuous.comp continuous_snd))
        exact (continuous_induced_rng (f := VectorSubbundle.inclusion (F₀ := ℝ))).2
          ((Trivial.homeomorphProd ℝ (EuclideanSpace ℝ (Fin 2))).symm.continuous.comp h) }
  let T : Trivialization ℝ
      (π ℝ (VectorSubbundle.Fiber (EuclideanSpace ℝ (Fin 2)) fun b =>
        (LinearMap.ker (EuclideanSpace.projₗ (𝕜 := ℝ) (1 : Fin 2)) :
          Submodule ℝ (Trivial ℝ (EuclideanSpace ℝ (Fin 2)) b)))) :=
    { toOpenPartialHomeomorph := H.toOpenPartialHomeomorph
      baseSet := univ
      open_baseSet := isOpen_univ
      source_eq := rfl
      target_eq := univ_prod_univ.symm
      proj_toFun := fun _ _ => rfl }
  have hT : T.IsLinear ℝ := ⟨fun _ _ => ⟨fun _ _ => rfl, fun _ _ => rfl⟩⟩
  let fb : FiberBundle ℝ (VectorSubbundle.Fiber (EuclideanSpace ℝ (Fin 2)) fun b =>
      (LinearMap.ker (EuclideanSpace.projₗ (𝕜 := ℝ) (1 : Fin 2)) :
        Submodule ℝ (Trivial ℝ (EuclideanSpace ℝ (Fin 2)) b))) :=
    { trivializationAtlas' := {T}
      trivializationAt' := fun _ => T
      mem_baseSet_trivializationAt' := mem_univ
      trivialization_mem_atlas' := fun _ => mem_singleton _
      totalSpaceMk_isInducing' := fun b => H.isInducing.of_comp_iff.1
        ((isInducing_const_prod (x := b)).2
          (Function.LeftInverse.isEmbedding (f := L)
            hL L.continuous
            ((PiLp.continuous_apply 2 _ 0).comp continuous_subtype_val)).isInducing) }
  refine ⟨fb, { trivialization_linear' := ?_, continuousOn_coordChange' := ?_ }⟩
  · intro e he
    obtain rfl : e = T := he.out
    exact hT
  · intro e e' he he'
    obtain rfl : e = T := he.out
    obtain rfl : e' = T := he'.out
    have : ∀ b, T.coordChangeL ℝ T b = ContinuousLinearEquiv.refl ℝ ℝ := fun b => by
      ext v
      rw [Trivialization.coordChangeL_apply']
      exacts [congrArg Prod.snd (H.apply_symm_apply (b, v)), ⟨mem_univ _, mem_univ _⟩]
    simp only [this]
    exact continuous_const.continuousOn

end Bundle

namespace Bundle

open Set Topology

/-- Over any base `B` (the empty one included, where nothing is said), the lines
`S b = ℝ × 0` of the product `B × ℝ²` form a vector subbundle with model fibre `ℝ`, of rank
`1` in a bundle of rank `2`: `IsVectorSubbundle` holds.
Catalogue: ht-def-vector-subbundle. -/
theorem isVectorSubbundle_line_trivial (B : Type*) [TopologicalSpace B] :
    IsVectorSubbundle ℝ (EuclideanSpace ℝ (Fin 2)) ℝ fun b =>
      (LinearMap.ker (EuclideanSpace.projₗ (𝕜 := ℝ) (1 : Fin 2)) :
        Submodule ℝ (Trivial B (EuclideanSpace ℝ (Fin 2)) b)) := by
  let L : ℝ →L[ℝ] LinearMap.ker (EuclideanSpace.projₗ (𝕜 := ℝ) (1 : Fin 2)) :=
    LinearMap.toContinuousLinearMap
      (LinearMap.codRestrict _ (LinearMap.toSpanSingleton ℝ _ (EuclideanSpace.single 0 1))
        fun t => by
          simp only [Fin.isValue, LinearMap.toSpanSingleton_apply, LinearMap.mem_ker, map_smul,
            PiLp.projₗ_apply, ne_eq, one_ne_zero, not_false_eq_true, PiLp.single_eq_of_ne,
            smul_eq_mul, mul_zero])
  have hL : ∀ v : LinearMap.ker (EuclideanSpace.projₗ (𝕜 := ℝ) (1 : Fin 2)),
      L ((v : EuclideanSpace ℝ (Fin 2)) 0) = v := by
    intro v
    have hv : (v : EuclideanSpace ℝ (Fin 2)) 1 = 0 := v.2
    refine Subtype.ext (PiLp.ext fun i => ?_)
    fin_cases i
    · simp only [Fin.isValue, L, LinearMap.coe_toContinuousLinearMap',
        LinearMap.codRestrict_apply, LinearMap.toSpanSingleton_apply, Fin.zero_eta,
        PiLp.smul_apply, PiLp.single_eq_same, smul_eq_mul, mul_one]
    · simp only [Fin.isValue, L, LinearMap.coe_toContinuousLinearMap',
        LinearMap.codRestrict_apply, LinearMap.toSpanSingleton_apply, Fin.mk_one,
        PiLp.smul_apply, ne_eq, one_ne_zero, not_false_eq_true, PiLp.single_eq_of_ne,
        smul_eq_mul, mul_zero, hv]
  let H : TotalSpace ℝ (VectorSubbundle.Fiber (EuclideanSpace ℝ (Fin 2)) fun b =>
      (LinearMap.ker (EuclideanSpace.projₗ (𝕜 := ℝ) (1 : Fin 2)) :
        Submodule ℝ (Trivial B (EuclideanSpace ℝ (Fin 2)) b))) ≃ₜ B × ℝ :=
    { toFun := fun x =>
        (x.proj, (x.snd : LinearMap.ker (EuclideanSpace.projₗ (𝕜 := ℝ) (1 : Fin 2))).1 0)
      invFun := fun p => ⟨p.1, L p.2⟩
      left_inv := fun x => congrArg (TotalSpace.mk' ℝ x.proj) (hL x.snd)
      right_inv := fun p => Prod.ext rfl (by
        simp only [Fin.isValue, L, LinearMap.coe_toContinuousLinearMap',
          LinearMap.codRestrict_apply, LinearMap.toSpanSingleton_apply, PiLp.smul_apply,
          PiLp.single_eq_same, smul_eq_mul, mul_one])
      continuous_toFun := by
        have h : Continuous fun p : B × EuclideanSpace ℝ (Fin 2) => (p.1, p.2 0) :=
          continuous_fst.prodMk ((PiLp.continuous_apply 2 _ 0).comp continuous_snd)
        exact h.comp ((Trivial.homeomorphProd B (EuclideanSpace ℝ (Fin 2))).continuous.comp
          (continuous_induced_dom (f := VectorSubbundle.inclusion (F₀ := ℝ))))
      continuous_invFun := by
        have h : Continuous fun p : B × ℝ =>
            (p.1, ((L p.2 : LinearMap.ker
              (EuclideanSpace.projₗ (𝕜 := ℝ) (1 : Fin 2))) : EuclideanSpace ℝ (Fin 2))) :=
          continuous_fst.prodMk (continuous_subtype_val.comp (L.continuous.comp continuous_snd))
        exact (continuous_induced_rng (f := VectorSubbundle.inclusion (F₀ := ℝ))).2
          ((Trivial.homeomorphProd B (EuclideanSpace ℝ (Fin 2))).symm.continuous.comp h) }
  let T : Trivialization ℝ
      (π ℝ (VectorSubbundle.Fiber (EuclideanSpace ℝ (Fin 2)) fun b =>
        (LinearMap.ker (EuclideanSpace.projₗ (𝕜 := ℝ) (1 : Fin 2)) :
          Submodule ℝ (Trivial B (EuclideanSpace ℝ (Fin 2)) b)))) :=
    { toOpenPartialHomeomorph := H.toOpenPartialHomeomorph
      baseSet := univ
      open_baseSet := isOpen_univ
      source_eq := rfl
      target_eq := univ_prod_univ.symm
      proj_toFun := fun _ _ => rfl }
  have hT : T.IsLinear ℝ := ⟨fun _ _ => ⟨fun _ _ => rfl, fun _ _ => rfl⟩⟩
  let fb : FiberBundle ℝ (VectorSubbundle.Fiber (EuclideanSpace ℝ (Fin 2)) fun b =>
      (LinearMap.ker (EuclideanSpace.projₗ (𝕜 := ℝ) (1 : Fin 2)) :
        Submodule ℝ (Trivial B (EuclideanSpace ℝ (Fin 2)) b))) :=
    { trivializationAtlas' := {T}
      trivializationAt' := fun _ => T
      mem_baseSet_trivializationAt' := mem_univ
      trivialization_mem_atlas' := fun _ => mem_singleton _
      totalSpaceMk_isInducing' := fun b => H.isInducing.of_comp_iff.1
        ((isInducing_const_prod (x := b)).2
          (Function.LeftInverse.isEmbedding (f := L)
            hL L.continuous
            ((PiLp.continuous_apply 2 _ 0).comp continuous_subtype_val)).isInducing) }
  refine ⟨fb, { trivialization_linear' := ?_, continuousOn_coordChange' := ?_ }⟩
  · intro e he
    obtain rfl : e = T := he.out
    exact hT
  · intro e e' he he'
    obtain rfl : e = T := he.out
    obtain rfl : e' = T := he'.out
    have : ∀ b, T.coordChangeL ℝ T b = ContinuousLinearEquiv.refl ℝ ℝ := fun b => by
      ext v
      rw [Trivialization.coordChangeL_apply']
      exacts [congrArg Prod.snd (H.apply_symm_apply (b, v)), ⟨mem_univ _, mem_univ _⟩]
    simp only [this]
    exact continuous_const.continuousOn

end Bundle
