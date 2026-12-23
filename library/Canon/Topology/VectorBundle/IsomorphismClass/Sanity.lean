import Canon.AlgebraicTopology.KTheory.Basic
import Canon.AlgebraicTopology.TQFT.Extended.CobordismHypothesis
import Canon.Topology.VectorBundle.IsomorphismClass
import Canon.Lemmas.FurtherTheory.VectorBundleCharts
import Canon.Lemmas.Topology.SphereVectorField
import Canon.Models.TautologicalLineOnePoint
import Canon.Topology.Models.MobiusBundle
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Topology.VectorBundle.FiniteDimensional

/-!
# Tests of vector bundles of rank `n` and their isomorphism classes

* The classical definition: a bundle has linear charts `U × 𝕜ⁿ ≃ₜ π⁻¹ U` around every point,
  whose changes are continuous into the linear automorphisms of `𝕜ⁿ`; conversely a map with
  linear fibres and such charts, or a bundle with fibres in any universe, is a bundle of this
  kind up to a fibrewise linear homeomorphism over the base.
* First properties: fibres are `𝕜ⁿ`, the projection is open, the zero section and scalar
  multiplication are continuous, a continuous fibrewise isomorphism is an isomorphism, a bundle
  is trivial exactly when it has a global frame, and over a point or in rank zero there is one
  class.
* Examples: the Möbius line bundle over the circle, the tangent bundle of the sphere and the
  tautological line bundle of the complex projective line, none of them trivial.
* Non-examples: a family of lines that jumps, and lines whose origins jump.
* The library's other forms of the notion agree with it: `Bundle.IsRankVectorBundle` for real
  scalars and `Bundle.ComplexVectorBundle` of constant rank for complex ones.
-/

namespace Bundle.VectorBundleOfRankSanity

open Bundle Set Topology Module
open scoped Manifold ContDiff

section General

variable {𝕜 : Type} [RCLike 𝕜] {B : Type*} [TopologicalSpace B] {n : ℕ}

/-- Every fibre has dimension `n`. -/
theorem finrank_fiber : ∀ (ξ : VectorBundleOfRank 𝕜 B n) (b : B), finrank 𝕜 (ξ.E b) = n :=
  fun ξ b => by
    rw [VectorBundle.finrank_eq 𝕜 (EuclideanSpace 𝕜 (Fin n)) ξ.E b, finrank_euclideanSpace_fin]

/-- Every fibre, with its topology, is linearly homeomorphic to `𝕜ⁿ`. -/
theorem exists_fiber_homeomorph : ∀ (ξ : VectorBundleOfRank 𝕜 B n) (b : B),
    ∃ e : ξ.E b ≃ₗ[𝕜] EuclideanSpace 𝕜 (Fin n), Continuous e ∧ Continuous e.symm :=
  fun ξ b =>
    let e := VectorBundle.continuousLinearEquivAt 𝕜 (EuclideanSpace 𝕜 (Fin n)) ξ.E b
    ⟨e.toLinearEquiv, e.continuous, e.symm.continuous⟩

/-- The projection is continuous, open and onto. -/
theorem isOpenMap_proj : ∀ ξ : VectorBundleOfRank 𝕜 B n,
    Continuous (TotalSpace.proj : TotalSpace (EuclideanSpace 𝕜 (Fin n)) ξ.E → B) ∧
      IsOpenMap (TotalSpace.proj : TotalSpace (EuclideanSpace 𝕜 (Fin n)) ξ.E → B) ∧
      Function.Surjective (TotalSpace.proj : TotalSpace (EuclideanSpace 𝕜 (Fin n)) ξ.E → B) :=
  fun _ => ⟨FiberBundle.continuous_proj _ _, FiberBundle.isOpenMap_proj _ _,
    FiberBundle.surjective_proj _ _⟩

/-- The zero section is continuous. -/
theorem continuous_zeroSection : ∀ ξ : VectorBundleOfRank 𝕜 B n,
    Continuous fun b : B => TotalSpace.mk' (EuclideanSpace 𝕜 (Fin n)) b (0 : ξ.E b) :=
  fun _ => Trivialization.continuous_zeroSection 𝕜

/-- Scalar multiplication on the fibres is continuous on the total space. -/
theorem continuous_smul : ∀ ξ : VectorBundleOfRank 𝕜 B n,
    Continuous fun q : 𝕜 × TotalSpace (EuclideanSpace 𝕜 (Fin n)) ξ.E =>
      TotalSpace.mk' (EuclideanSpace 𝕜 (Fin n)) q.2.proj (q.1 • q.2.2) :=
  fun _ => FurtherTheory.VectorBundleCharts.continuous_smul_totalSpace

/-- Over a Hausdorff base the total space is Hausdorff. -/
theorem t2Space_totalSpace [T2Space B] : ∀ ξ : VectorBundleOfRank 𝕜 B n,
    T2Space (TotalSpace (EuclideanSpace 𝕜 (Fin n)) ξ.E) :=
  fun _ => FurtherTheory.VectorBundleCharts.t2Space_totalSpace _ _

/-- The classical local triviality: around every point there is a homeomorphism
`U × 𝕜ⁿ ≃ₜ π⁻¹ U` over `U` that is a linear isomorphism on every fibre. -/
theorem exists_linearChart : ∀ (ξ : VectorBundleOfRank 𝕜 B n) (b : B),
    ∃ U : Set B, IsOpen U ∧ b ∈ U ∧ ∃ φ : ↥U × EuclideanSpace 𝕜 (Fin n) ≃ₜ
      ↥(TotalSpace.proj ⁻¹' U : Set (TotalSpace (EuclideanSpace 𝕜 (Fin n)) ξ.E)),
      ∀ u : ↥U, ∃ f : EuclideanSpace 𝕜 (Fin n) ≃ₗ[𝕜] ξ.E u,
        ∀ v, (φ (u, v) : TotalSpace (EuclideanSpace 𝕜 (Fin n)) ξ.E) = ⟨u, f v⟩ :=
  fun _ b => FurtherTheory.VectorBundleCharts.exists_linearChart b

/-- The structure group is `GLₙ(𝕜)`: any two such charts over the same set differ by a map into
the linear automorphisms of `𝕜ⁿ` that is continuous in the operator norm. -/
theorem exists_continuous_transition (ξ : VectorBundleOfRank 𝕜 B n) {U : Set B}
    (φ φ' : ↥U × EuclideanSpace 𝕜 (Fin n) ≃ₜ
      ↥(TotalSpace.proj ⁻¹' U : Set (TotalSpace (EuclideanSpace 𝕜 (Fin n)) ξ.E)))
    (hφ : ∀ u : ↥U, ∃ f : EuclideanSpace 𝕜 (Fin n) ≃ₗ[𝕜] ξ.E u,
      ∀ v, (φ (u, v) : TotalSpace (EuclideanSpace 𝕜 (Fin n)) ξ.E) = ⟨u, f v⟩)
    (hφ' : ∀ u : ↥U, ∃ f : EuclideanSpace 𝕜 (Fin n) ≃ₗ[𝕜] ξ.E u,
      ∀ v, (φ' (u, v) : TotalSpace (EuclideanSpace 𝕜 (Fin n)) ξ.E) = ⟨u, f v⟩) :
    ∃ θ : ↥U → EuclideanSpace 𝕜 (Fin n) ≃L[𝕜] EuclideanSpace 𝕜 (Fin n),
      Continuous (fun u => (θ u : EuclideanSpace 𝕜 (Fin n) →L[𝕜] EuclideanSpace 𝕜 (Fin n))) ∧
      ∀ u v, φ' (u, v) = φ (u, θ u v) := by
  choose f hf using hφ
  choose f' hf' using hφ'
  have key : ∀ u v, φ' (u, v) = φ (u, ((f' u).trans (f u).symm) v) := fun u v =>
    Subtype.ext (by rw [hf, hf', LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply])
  exact ⟨fun u => ((f' u).trans (f u).symm).toContinuousLinearEquiv,
    FurtherTheory.VectorBundleCharts.continuous_transition φ φ' _ key, key⟩

/-- The classical definition gives a bundle: a continuous map `p : T → B` with a vector space
structure on every fibre and linear charts around every point is, up to a homeomorphism over `B`
that is linear on the fibres, a bundle of rank `n`. The total space may be in any universe. -/
theorem exists_of_linearCharts {T : Type*} [TopologicalSpace T] {p : T → B}
    [∀ b, AddCommGroup {x : T // p x = b}] [∀ b, Module 𝕜 {x : T // p x = b}]
    (hp : Continuous p)
    (hc : ∀ b, ∃ U : Set B, IsOpen U ∧ b ∈ U ∧
      ∃ φ : ↥U × EuclideanSpace 𝕜 (Fin n) ≃ₜ ↥(p ⁻¹' U),
        ∀ u : ↥U, ∃ f : EuclideanSpace 𝕜 (Fin n) ≃ₗ[𝕜] {x : T // p x = u},
          ∀ v, (φ (u, v) : T) = f v) :
    ∃ (ξ : VectorBundleOfRank 𝕜 B n) (H : TotalSpace (EuclideanSpace 𝕜 (Fin n)) ξ.E ≃ₜ T),
      ∀ b, ∃ f : ξ.E b ≃ₗ[𝕜] {x : T // p x = b}, ∀ v, H ⟨b, v⟩ = f v := by
  obtain ⟨Z, H, hH⟩ := FurtherTheory.VectorBundleCharts.exists_core_of_linearCharts hp hc
  exact ⟨{ E := Z.Fiber }, H, hH⟩

/-- Fibres in `Type` lose nothing: every vector bundle with model fibre `𝕜ⁿ`, its fibres in any
universe, is isomorphic to one of rank `n` in the sense tested. -/
theorem exists_of_vectorBundle (E : B → Type*) [∀ b, AddCommGroup (E b)] [∀ b, Module 𝕜 (E b)]
    [∀ b, TopologicalSpace (E b)] [TopologicalSpace (TotalSpace (EuclideanSpace 𝕜 (Fin n)) E)]
    [FiberBundle (EuclideanSpace 𝕜 (Fin n)) E]
    [VectorBundle 𝕜 (EuclideanSpace 𝕜 (Fin n)) E] :
    ∃ (ξ : VectorBundleOfRank 𝕜 B n) (h : ∀ b, ξ.E b ≃ₗ[𝕜] E b),
      Continuous (fun z : TotalSpace (EuclideanSpace 𝕜 (Fin n)) ξ.E =>
        TotalSpace.mk' (EuclideanSpace 𝕜 (Fin n)) z.proj (h z.proj z.2)) ∧
      Continuous fun z : TotalSpace (EuclideanSpace 𝕜 (Fin n)) E =>
        TotalSpace.mk' (EuclideanSpace 𝕜 (Fin n)) z.proj ((h z.proj).symm z.2) := by
  let Z : VectorBundleCore 𝕜 B (EuclideanSpace 𝕜 (Fin n)) B :=
    { baseSet := fun i => (trivializationAt (EuclideanSpace 𝕜 (Fin n)) E i).baseSet
      isOpen_baseSet := fun i => (trivializationAt _ E i).open_baseSet
      indexAt := id
      mem_baseSet_at := mem_baseSet_trivializationAt _ E
      coordChange := fun i j x => ((trivializationAt (EuclideanSpace 𝕜 (Fin n)) E i).coordChangeL 𝕜
        (trivializationAt (EuclideanSpace 𝕜 (Fin n)) E j) x : _ →L[𝕜] _)
      coordChange_self := fun i x hx v => by
        rw [ContinuousLinearEquiv.coe_coe, Trivialization.coordChangeL_apply _ _ ⟨hx, hx⟩,
          Trivialization.apply_mk_symm _ hx]
      continuousOn_coordChange := fun i j => continuousOn_coordChange 𝕜 _ _
      coordChange_comp := fun i j k x hx v => by
        simp only [ContinuousLinearEquiv.coe_coe]
        rw [Trivialization.coordChangeL_apply _ _ hx.1,
          Trivialization.coordChangeL_apply _ _ ⟨hx.1.2, hx.2⟩,
          Trivialization.coordChangeL_apply _ _ ⟨hx.1.1, hx.2⟩,
          Trivialization.symm_apply_apply_mk _ hx.1.2] }
  let h : ∀ b, Z.Fiber b ≃ₗ[𝕜] E b := fun b =>
    ((trivializationAt (EuclideanSpace 𝕜 (Fin n)) E b).linearEquivAt 𝕜 b
      (mem_baseSet_trivializationAt _ E b)).symm
  have hcont : Continuous fun z : TotalSpace (EuclideanSpace 𝕜 (Fin n)) Z.Fiber =>
      TotalSpace.mk' (EuclideanSpace 𝕜 (Fin n)) z.proj (h z.proj z.2) := by
    refine continuous_iff_continuousAt.2 fun z₀ => ?_
    rw [FiberBundle.continuousAt_totalSpace]
    refine ⟨Z.continuous_proj.continuousAt, ?_⟩
    have hsrc : z₀ ∈ (Z.localTriv z₀.proj).source := mem_baseSet_trivializationAt _ E _
    refine (continuousAt_snd.comp ((Z.localTriv z₀.proj).continuousAt hsrc)).congr ?_
    filter_upwards [Z.continuous_proj.continuousAt
      ((trivializationAt _ E z₀.proj).open_baseSet.mem_nhds
        (mem_baseSet_trivializationAt (EuclideanSpace 𝕜 (Fin n)) E z₀.proj))] with z hz
    exact Trivialization.coordChangeL_apply _ _ ⟨mem_baseSet_trivializationAt _ E _, hz⟩ _
  exact ⟨{ E := Z.Fiber }, h, hcont,
    FurtherTheory.VectorBundleCharts.continuous_symm_of_continuous h hcont⟩

/-- Isomorphic means homeomorphic total spaces, over the base and linearly on every fibre. In
particular the choice of the atlas does not matter. -/
theorem isomorphic_iff_exists_homeomorph (ξ η : VectorBundleOfRank 𝕜 B n) :
    ξ.Isomorphic η ↔ ∃ H : TotalSpace (EuclideanSpace 𝕜 (Fin n)) ξ.E ≃ₜ
      TotalSpace (EuclideanSpace 𝕜 (Fin n)) η.E,
      ∀ b, ∃ f : ξ.E b ≃ₗ[𝕜] η.E b, ∀ v, H ⟨b, v⟩ = ⟨b, f v⟩ := by
  constructor
  · rintro ⟨h, h₁, h₂⟩
    exact ⟨{ toFun := fun z => ⟨z.proj, h z.proj z.2⟩
             invFun := fun z => ⟨z.proj, (h z.proj).symm z.2⟩
             left_inv := fun z => congrArg (TotalSpace.mk z.proj) ((h _).symm_apply_apply _)
             right_inv := fun z => congrArg (TotalSpace.mk z.proj) ((h _).apply_symm_apply _)
             continuous_toFun := h₁
             continuous_invFun := h₂ }, fun b => ⟨h b, fun _ => rfl⟩⟩
  · rintro ⟨H, hH⟩
    choose f hf using hH
    refine ⟨f, H.continuous.congr fun z => hf z.proj z.2, H.symm.continuous.congr fun z => ?_⟩
    refine H.injective ?_
    rw [H.apply_symm_apply, hf, LinearEquiv.apply_symm_apply]

/-- The atlas does not matter: with any other atlas of linear charts for the same fibres and the
same topologies, a bundle stays in its class. -/
theorem isomorphic_of_other_atlas (ξ : VectorBundleOfRank 𝕜 B n)
    (A : FiberBundle (EuclideanSpace 𝕜 (Fin n)) ξ.E)
    (hA : letI := A; VectorBundle 𝕜 (EuclideanSpace 𝕜 (Fin n)) ξ.E) :
    ξ.Isomorphic (@VectorBundleOfRank.mk 𝕜 _ B _ n ξ.E ξ.addCommGroup ξ.module
      ξ.topologicalSpaceFiber ξ.totalSpace A hA) :=
  ⟨fun b => LinearEquiv.refl 𝕜 (ξ.E b), continuous_id, continuous_id⟩

/-- A continuous map over `B` that is a linear isomorphism on every fibre is an isomorphism. -/
theorem isomorphic_of_continuous (ξ η : VectorBundleOfRank 𝕜 B n)
    (h : ∀ b, ξ.E b ≃ₗ[𝕜] η.E b)
    (hh : Continuous fun z : TotalSpace (EuclideanSpace 𝕜 (Fin n)) ξ.E =>
      TotalSpace.mk' (EuclideanSpace 𝕜 (Fin n)) z.proj (h z.proj z.2)) :
    ξ.Isomorphic η :=
  ⟨h, hh, FurtherTheory.VectorBundleCharts.continuous_symm_of_continuous h hh⟩

/-- A bundle is trivial if and only if it has `n` continuous sections that are independent in
every fibre. -/
theorem isomorphic_trivial_iff_exists_frame (ξ : VectorBundleOfRank 𝕜 B n) :
    ξ.Isomorphic (VectorBundleOfRank.trivial 𝕜 B n) ↔
      ∃ s : Fin n → (b : B) → ξ.E b,
        (∀ i, Continuous fun b => TotalSpace.mk' (EuclideanSpace 𝕜 (Fin n)) b (s i b)) ∧
        ∀ b, LinearIndependent 𝕜 fun i => s i b := by
  constructor
  · rintro ⟨h, -, h₂⟩
    let c := (EuclideanSpace.basisFun (Fin n) 𝕜).toBasis
    refine ⟨fun i b => (h b).symm (c i), fun i => ?_, fun b => ?_⟩
    · have hsec : Continuous fun b : B =>
          TotalSpace.mk' (EuclideanSpace 𝕜 (Fin n))
            (E := Trivial B (EuclideanSpace 𝕜 (Fin n))) b (c i) :=
        ((Trivial.homeomorphProd B (EuclideanSpace 𝕜 (Fin n))).symm.continuous.comp
          (continuous_id.prodMk continuous_const)).congr fun _ => rfl
      exact h₂.comp hsec
    · exact c.linearIndependent.map' (h b).symm.toLinearMap (h b).symm.ker
  · rintro ⟨s, hs, hli⟩
    obtain ⟨h, h₁, h₂⟩ := FurtherTheory.VectorBundleCharts.exists_trivial_equiv_of_frame
      (by rw [Fintype.card_fin, finrank_euclideanSpace_fin]) s hs hli
      (EuclideanSpace.basisFun (Fin n) 𝕜).toBasis
    exact ⟨fun b => (h b).symm, h₂, h₁⟩

/-- Over a point, or a base with at most one point, every bundle is trivial. -/
theorem isomorphic_trivial_of_subsingleton [Subsingleton B] (ξ : VectorBundleOfRank 𝕜 B n) :
    ξ.Isomorphic (VectorBundleOfRank.trivial 𝕜 B n) := by
  refine (isomorphic_trivial_iff_exists_frame ξ).2 ⟨fun i b =>
    (VectorBundle.continuousLinearEquivAt 𝕜 (EuclideanSpace 𝕜 (Fin n)) ξ.E b).symm
      ((EuclideanSpace.basisFun (Fin n) 𝕜).toBasis i), fun i => ?_, fun b => ?_⟩
  · exact continuous_of_discreteTopology
  · exact (EuclideanSpace.basisFun (Fin n) 𝕜).toBasis.linearIndependent.map'
      (VectorBundle.continuousLinearEquivAt 𝕜 (EuclideanSpace 𝕜 (Fin n)) ξ.E
        b).symm.toLinearEquiv.toLinearMap
      (LinearEquiv.ker _)

/-- A bundle covered by linear charts whose changes are all the identity (trivial structure group)
is trivial. -/
theorem isomorphic_trivial_of_identity_transitions (ξ : VectorBundleOfRank 𝕜 B n)
    (U : B → Set B) (hU : ∀ b, IsOpen (U b)) (hm : ∀ b, b ∈ U b)
    (φ : ∀ b, ↥(U b) × EuclideanSpace 𝕜 (Fin n) → TotalSpace (EuclideanSpace 𝕜 (Fin n)) ξ.E)
    (hφ : ∀ b, Continuous (φ b))
    (f : ∀ (b : B) (u : ↥(U b)), EuclideanSpace 𝕜 (Fin n) ≃ₗ[𝕜] ξ.E u)
    (hf : ∀ b u v, φ b (u, v) = ⟨u, f b u v⟩)
    (hid : ∀ b b' x (hx : x ∈ U b) (hx' : x ∈ U b') v, φ b (⟨x, hx⟩, v) = φ b' (⟨x, hx'⟩, v)) :
    ξ.Isomorphic (VectorBundleOfRank.trivial 𝕜 B n) := by
  refine (isomorphic_trivial_iff_exists_frame ξ).2
    ⟨fun i b => f b ⟨b, hm b⟩ ((EuclideanSpace.basisFun (Fin n) 𝕜).toBasis i), fun i => ?_,
      fun b => (EuclideanSpace.basisFun (Fin n) 𝕜).toBasis.linearIndependent.map'
        (f b ⟨b, hm b⟩).toLinearMap (LinearEquiv.ker _)⟩
  refine continuous_iff_continuousAt.2 fun b => ContinuousOn.continuousAt
    (continuousOn_iff_continuous_domRestrict.2 ?_) ((hU b).mem_nhds (hm b))
  refine ((hφ b).comp (continuous_id.prodMk
    (continuous_const (y := (EuclideanSpace.basisFun (Fin n) 𝕜).toBasis i)))).congr fun x => ?_
  exact (hid b x.1 x.1 x.2 (hm x.1) _).trans (hf _ _ _)

/-- Continuous transition functions that satisfy the cocycle law are those of some bundle. -/
theorem exists_of_cocycle {ι : Type} (U : ι → Set B) (hU : ∀ i, IsOpen (U i))
    (hcov : ∀ b, ∃ i, b ∈ U i)
    (θ : ι → ι → B → EuclideanSpace 𝕜 (Fin n) →L[𝕜] EuclideanSpace 𝕜 (Fin n))
    (hθ : ∀ i j, ContinuousOn (θ i j) (U i ∩ U j))
    (hid : ∀ i, ∀ x ∈ U i, ∀ v, θ i i x v = v)
    (hcocycle : ∀ i j k, ∀ x ∈ U i ∩ U j ∩ U k, ∀ v, θ j k x (θ i j x v) = θ i k x v) :
    ∃ (ξ : VectorBundleOfRank 𝕜 B n)
      (φ : ∀ i, ↥(U i) × EuclideanSpace 𝕜 (Fin n) → TotalSpace (EuclideanSpace 𝕜 (Fin n)) ξ.E),
      (∀ i, Continuous (φ i)) ∧
      (∀ i (u : ↥(U i)), ∃ f : EuclideanSpace 𝕜 (Fin n) ≃ₗ[𝕜] ξ.E u, ∀ v, φ i (u, v) = ⟨u, f v⟩) ∧
      ∀ i j x (hi : x ∈ U i) (hj : x ∈ U j) v, φ i (⟨x, hi⟩, v) = φ j (⟨x, hj⟩, θ i j x v) := by
  choose idx hidx using hcov
  let Z : VectorBundleCore 𝕜 B (EuclideanSpace 𝕜 (Fin n)) ι :=
    ⟨U, hU, idx, hidx, θ, hid, hθ, hcocycle⟩
  refine ⟨{ E := Z.Fiber },
    fun i q => (Z.localTriv i).toOpenPartialHomeomorph.symm ((q.1 : B), q.2), fun i => ?_,
    fun i u => ⟨((Z.localTriv i).linearEquivAt 𝕜 u u.2).symm, fun v => ?_⟩,
    fun i j x hi hj v => ?_⟩
  · exact (Z.localTriv i).toOpenPartialHomeomorph.continuousOn_symm.comp_continuous (by fun_prop)
      fun q => (Z.mem_localTriv_target i _).2 q.1.2
  · exact ((Z.localTriv i).mk_symm u.2 v).symm
  · exact congrArg (TotalSpace.mk x) (hcocycle i j (idx x) x ⟨⟨hi, hj⟩, hidx x⟩ v).symm

/-- A bundle is determined up to isomorphism by the transition functions of a cover by linear
charts. -/
theorem isomorphic_of_transitions_eq (ξ η : VectorBundleOfRank 𝕜 B n) (U : B → Set B)
    (hU : ∀ b, IsOpen (U b)) (hm : ∀ b, b ∈ U b)
    (φ : ∀ b, ↥(U b) × EuclideanSpace 𝕜 (Fin n) ≃ₜ
      ↥(TotalSpace.proj ⁻¹' U b : Set (TotalSpace (EuclideanSpace 𝕜 (Fin n)) ξ.E)))
    (ψ : ∀ b, ↥(U b) × EuclideanSpace 𝕜 (Fin n) → TotalSpace (EuclideanSpace 𝕜 (Fin n)) η.E)
    (hψ : ∀ b, Continuous (ψ b))
    (f : ∀ (b : B) (u : ↥(U b)), EuclideanSpace 𝕜 (Fin n) ≃ₗ[𝕜] ξ.E u)
    (g : ∀ (b : B) (u : ↥(U b)), EuclideanSpace 𝕜 (Fin n) ≃ₗ[𝕜] η.E u)
    (hf : ∀ b u v, (φ b (u, v) : TotalSpace (EuclideanSpace 𝕜 (Fin n)) ξ.E) = ⟨u, f b u v⟩)
    (hg : ∀ b u v, ψ b (u, v) = ⟨u, g b u v⟩)
    (hθ : ∀ b b' x (hx : x ∈ U b) (hx' : x ∈ U b') v v',
      f b ⟨x, hx⟩ v = f b' ⟨x, hx'⟩ v' → g b ⟨x, hx⟩ v = g b' ⟨x, hx'⟩ v') :
    ξ.Isomorphic η := by
  let h : ∀ x, ξ.E x ≃ₗ[𝕜] η.E x := fun x => (f x ⟨x, hm x⟩).symm.trans (g x ⟨x, hm x⟩)
  have hh : ∀ b x (hx : x ∈ U b) (w : ξ.E x),
      h x w = g b ⟨x, hx⟩ ((f b ⟨x, hx⟩).symm w) := fun b x hx w =>
    hθ x b x (hm x) hx _ _ (((f x ⟨x, hm x⟩).apply_symm_apply w).trans
      ((f b ⟨x, hx⟩).apply_symm_apply w).symm)
  refine isomorphic_of_continuous ξ η h (continuous_iff_continuousAt.2 fun z₀ => ?_)
  refine ContinuousOn.continuousAt (continuousOn_iff_continuous_domRestrict.2 ?_)
    (((hU z₀.proj).preimage (FiberBundle.continuous_proj _ ξ.E)).mem_nhds (hm z₀.proj))
  refine ((hψ z₀.proj).comp (φ z₀.proj).symm.continuous).congr fun z => ?_
  obtain ⟨⟨u, v⟩, rfl⟩ := (φ z₀.proj).surjective z
  rw [Function.comp_apply, Homeomorph.symm_apply_apply, hg]
  change _ = TotalSpace.mk' (EuclideanSpace 𝕜 (Fin n))
    (φ z₀.proj (u, v) : TotalSpace (EuclideanSpace 𝕜 (Fin n)) ξ.E).proj
    (h _ (φ z₀.proj (u, v) : TotalSpace (EuclideanSpace 𝕜 (Fin n)) ξ.E).2)
  rw [hf, hh z₀.proj u u.2, LinearEquiv.symm_apply_apply]

/-- The total space of the trivial bundle is the product `B × 𝕜ⁿ`, over `B`. -/
theorem exists_trivial_homeomorph_prod (𝕜 : Type) [RCLike 𝕜] (B : Type*) [TopologicalSpace B]
    (n : ℕ) : ∃ H : TotalSpace (EuclideanSpace 𝕜 (Fin n)) (VectorBundleOfRank.trivial 𝕜 B n).E ≃ₜ
      B × EuclideanSpace 𝕜 (Fin n),
      ∀ b, ∃ f : (VectorBundleOfRank.trivial 𝕜 B n).E b ≃ₗ[𝕜] EuclideanSpace 𝕜 (Fin n),
        ∀ v, H ⟨b, v⟩ = (b, f v) :=
  ⟨Trivial.homeomorphProd B _, fun _ => ⟨LinearEquiv.refl 𝕜 _, fun _ => rfl⟩⟩

/-- Over a point there is exactly one class in each rank. -/
theorem vectOfRank_punit (x : VectOfRank 𝕜 PUnit.{1} n) : x = default :=
  Quotient.inductionOn x fun ξ => Quotient.sound (isomorphic_trivial_of_subsingleton ξ)

/-- In rank zero there is exactly one class over every base. -/
theorem vectOfRank_zero (x : VectOfRank 𝕜 B 0) : x = default :=
  Quotient.inductionOn x fun ξ => Quotient.sound ((isomorphic_trivial_iff_exists_frame ξ).2
    ⟨fun i => i.elim0, fun i => i.elim0, fun _ => linearIndependent_empty_type⟩)

end General

section OtherForms

variable {B : Type*} [TopologicalSpace B] {n : ℕ}

/-- A real bundle of rank `n` is a family with the property `IsRankVectorBundle`. -/
theorem isRankVectorBundle (ξ : VectorBundleOfRank ℝ B n) : IsRankVectorBundle n ξ.E where
  finiteDimensional b := VectorBundle.finiteDimensional ℝ (EuclideanSpace ℝ (Fin n)) ξ.E b
  finrank_eq := finrank_fiber ξ
  exists_trivialization b := ⟨trivializationAt (EuclideanSpace ℝ (Fin n)) ξ.E b,
    mem_baseSet_trivializationAt _ _ b, inferInstance⟩

/-- A family with the property `IsRankVectorBundle` is a bundle of rank `n`, up to a homeomorphism
over the base that is linear on the fibres. -/
theorem exists_of_isRankVectorBundle (V : B → Type*) [∀ b, AddCommGroup (V b)]
    [∀ b, Module ℝ (V b)] [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin n)) V)]
    [IsRankVectorBundle n V] :
    ∃ (ξ : VectorBundleOfRank ℝ B n) (H : TotalSpace (EuclideanSpace ℝ (Fin n)) ξ.E ≃ₜ
      TotalSpace (EuclideanSpace ℝ (Fin n)) V),
      ∀ b, ∃ f : ξ.E b ≃ₗ[ℝ] V b, ∀ v, H ⟨b, v⟩ = ⟨b, f v⟩ := by
  have hp : Continuous (TotalSpace.proj : TotalSpace (EuclideanSpace ℝ (Fin n)) V → B) :=
    continuous_iff_continuousAt.2 fun z => by
      obtain ⟨e, he, -⟩ := IsRankVectorBundle.exists_trivialization (n := n) (V := V) z.proj
      exact e.continuousAt_proj (e.mem_source.2 he)
  obtain ⟨Z, H, hH⟩ := FurtherTheory.VectorBundleCharts.exists_core_of_family
    (𝕜 := ℝ) (F := EuclideanSpace ℝ (Fin n)) hp
    (fun b => { toFun := fun v => ⟨⟨b, v⟩, rfl⟩
                invFun := fun x => x.2 ▸ x.1.2
                left_inv := fun v => rfl
                right_inv := by rintro ⟨⟨b', v⟩, rfl⟩; rfl }) fun b => by
      obtain ⟨e, he, hlin⟩ := IsRankVectorBundle.exists_trivialization (n := n) (V := V) b
      exact ⟨e.baseSet, e.open_baseSet, he, (e.preimageHomeomorph subset_rfl).symm,
        fun u => ⟨(e.linearEquivAt ℝ u u.2).symm, fun v => by
          rw [Trivialization.preimageHomeomorph_symm_apply]
          exact (e.mk_symm u.2 v).symm⟩⟩
  exact ⟨{ E := Z.Fiber }, H, hH⟩

/-- Complex bundles of rank `n` are isomorphic exactly when they are isomorphic as complex vector
bundles of finite rank. -/
theorem isomorphic_iff_complexVectorBundle (ξ η : VectorBundleOfRank ℂ B n) :
    ξ.Isomorphic η ↔ (ComplexVectorBundle.ofVectorBundle (EuclideanSpace ℂ (Fin n)) ξ.E).Isomorphic
      (ComplexVectorBundle.ofVectorBundle (EuclideanSpace ℂ (Fin n)) η.E) := by
  have key : ∀ (ζ θ : VectorBundleOfRank ℂ B n) (h : ∀ b, ζ.E b ≃ₗ[ℂ] θ.E b),
      Continuous (fun z : TotalSpace (EuclideanSpace ℂ (Fin n)) ζ.E =>
        TotalSpace.mk' (EuclideanSpace ℂ (Fin n)) z.proj (h z.proj z.2)) ↔
      @Continuous (TotalSpace ℂ ζ.E) (TotalSpace ℂ θ.E)
        (ComplexVectorBundle.ofVectorBundle (EuclideanSpace ℂ (Fin n)) ζ.E).totalSpace
        (ComplexVectorBundle.ofVectorBundle (EuclideanSpace ℂ (Fin n)) θ.E).totalSpace
        (fun z => ⟨z.proj, h z.proj z.2⟩) := fun ζ θ h => by
    let _ : TopologicalSpace (TotalSpace ℂ ζ.E) :=
      (ComplexVectorBundle.ofVectorBundle (EuclideanSpace ℂ (Fin n)) ζ.E).totalSpace
    let _ : TopologicalSpace (TotalSpace ℂ θ.E) :=
      (ComplexVectorBundle.ofVectorBundle (EuclideanSpace ℂ (Fin n)) θ.E).totalSpace
    constructor
    · intro hc
      exact continuous_induced_rng.2 (hc.comp (continuous_induced_dom
        (f := fun z : TotalSpace ℂ ζ.E =>
          (⟨z.proj, z.2⟩ : TotalSpace (EuclideanSpace ℂ (Fin n)) ζ.E))))
    · intro hc
      have hI : Continuous fun z : TotalSpace (EuclideanSpace ℂ (Fin n)) ζ.E =>
          (⟨z.proj, z.2⟩ : TotalSpace ℂ ζ.E) := continuous_induced_rng.2 continuous_id
      exact continuous_induced_dom.comp (hc.comp hI)
  exact exists_congr fun h => and_congr (key ξ η h) (key η ξ fun b => (h b).symm)

/-- A complex vector bundle all of whose fibres have dimension `n` is, up to isomorphism, a bundle
of rank `n`. -/
theorem exists_of_complexVectorBundle (ζ : ComplexVectorBundle B)
    (hn : ∀ b, finrank ℂ (ζ.E b) = n) :
    ∃ ξ : VectorBundleOfRank ℂ B n,
      (ComplexVectorBundle.ofVectorBundle (EuclideanSpace ℂ (Fin n)) ξ.E).Isomorphic ζ := by
  obtain ⟨Z, H, hH⟩ := FurtherTheory.VectorBundleCharts.exists_core_of_family
    (𝕜 := ℂ) (F := EuclideanSpace ℂ (Fin n)) ζ.continuous_proj
    (fun b => { toFun := fun v => ⟨⟨b, v⟩, rfl⟩
                invFun := fun x => x.2 ▸ x.1.2
                left_inv := fun v => rfl
                right_inv := by rintro ⟨⟨b', v⟩, rfl⟩; rfl }) fun b => by
      obtain ⟨G, i₁, i₂, i₃, U, φ, ψ, hU, hb, hψφ, hφψ, hφc, hψc⟩ := ζ.locallyTrivial b
      let e : ∀ u : ↥U, ζ.E u ≃ₗ[ℂ] G := fun u =>
        LinearEquiv.ofLinearMap (φ u) (ψ u) (LinearMap.ext (hφψ u u.2)) (LinearMap.ext (hψφ u u.2))
      have hG : finrank ℂ G = finrank ℂ (EuclideanSpace ℂ (Fin n)) := by
        rw [finrank_euclideanSpace_fin, ← hn b, (e ⟨b, hb⟩).finrank_eq]
      let a : EuclideanSpace ℂ (Fin n) ≃L[ℂ] G := ContinuousLinearEquiv.ofFinrankEq hG.symm
      refine ⟨U, hU, hb,
        { toFun := fun q => ⟨⟨q.1, ψ q.1 (a q.2)⟩, q.1.2⟩
          invFun := fun z => (⟨z.1.proj, z.2⟩, a.symm (φ z.1.proj z.1.2))
          left_inv := fun q => Prod.ext rfl
            ((congrArg a.symm (hφψ q.1 q.1.2 _)).trans (a.symm_apply_apply q.2))
          right_inv := fun z => Subtype.ext (congrArg (TotalSpace.mk z.1.proj)
            ((congrArg (ψ z.1.proj) (a.apply_symm_apply _)).trans (hψφ _ z.2 _)))
          continuous_toFun := (hψc.comp_continuous
            (f := fun q : ↥U × EuclideanSpace ℂ (Fin n) => ((q.1 : B), a q.2)) (by fun_prop)
            fun q => ⟨q.1.2, trivial⟩).subtype_mk _
          continuous_invFun := ((ζ.continuous_proj.comp continuous_subtype_val).subtype_mk _).prodMk
            (a.symm.continuous.comp (continuous_snd.comp
              (hφc.comp_continuous continuous_subtype_val fun z => z.2))) },
        fun u => ⟨a.toLinearEquiv.trans (e u).symm, fun v => rfl⟩⟩
  choose f hf using hH
  refine ⟨{ E := Z.Fiber }, f, ?_, ?_⟩
  · exact (H.continuous.comp continuous_induced_dom).congr fun z => hf z.proj z.2
  · refine continuous_induced_rng.2 (H.symm.continuous.congr fun z => H.injective ?_)
    refine (H.apply_symm_apply z).trans ?_
    exact ((hf z.proj ((f z.proj).symm z.2)).trans (congrArg (TotalSpace.mk z.proj)
      ((f z.proj).apply_symm_apply z.2))).symm

end OtherForms

/-- The Möbius line bundle over the circle. -/
noncomputable def mobius : VectorBundleOfRank ℝ Circle 1 where
  E := Mobius.core.Fiber
  addCommGroup := Mobius.core.addCommGroupFiber
  module := Mobius.core.moduleFiber
  fiberBundle := Mobius.core.fiberBundle
  vectorBundle := Mobius.core.vectorBundle

/-- The Möbius line bundle is not trivial. -/
theorem not_isomorphic_mobius_trivial :
    ¬ mobius.Isomorphic (VectorBundleOfRank.trivial ℝ Circle 1) := by
  intro h
  obtain ⟨s, hs, hli⟩ := (isomorphic_trivial_iff_exists_frame mobius).1 h
  let t : (z : Circle) → MobiusLine z := fun z => s 0 z
  have ht : ∀ z, t z ≠ 0 := fun z => (hli z).ne_zero 0
  refine Mobius.not_exists_continuous_unit_section ⟨fun z => ⟨z, ‖t z‖⁻¹ • t z⟩, ?_,
    fun z => ⟨rfl, norm_smul_inv_norm (𝕜 := ℝ) (ht z)⟩⟩
  have hnorm : Continuous fun z => ‖t z‖ := by
    refine (Real.continuous_sqrt.comp (Continuous.inner_bundle
      (F := EuclideanSpace ℝ (Fin 1)) (E := MobiusLine) (b := id)
      (v := t) (w := t) (hs 0) (hs 0))).congr fun z => ?_
    exact (norm_eq_sqrt_real_inner (F := MobiusLine z) (t z)).symm
  exact (continuous_smul mobius).comp
    ((hnorm.inv₀ fun z => norm_ne_zero_iff.2 (ht z)).prodMk (hs 0))

/-- There are at least two classes of real line bundles over the circle. -/
theorem exists_two_realVectOfRank_circle : ∃ x y : RealVectOfRank Circle 1, x ≠ y :=
  ⟨VectOfRank.mk mobius, default, fun h => not_isomorphic_mobius_trivial (Quotient.exact h)⟩

/-- The tangent bundle of a manifold modelled on `ℝⁿ`. -/
noncomputable def tangent (n : ℕ) (M : Type) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) 1 M] :
    VectorBundleOfRank ℝ M n where
  E := (TangentSpace (𝓡 n) : M → Type)

/-- The ambient space of the two-dimensional sphere has dimension three. -/
local instance finrank_three : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨by simp⟩

/-- The tangent bundle of the two-dimensional sphere is not trivial. -/
theorem not_isomorphic_tangent_sphere_trivial :
    ¬ (tangent 2 (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)).Isomorphic
      (VectorBundleOfRank.trivial ℝ _ 2) := by
  intro h
  obtain ⟨s, hs, hli⟩ :=
    (isomorphic_trivial_iff_exists_frame
      (tangent 2 (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))).1 h
  let inc : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → EuclideanSpace ℝ (Fin 3) := Subtype.val
  let w : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → EuclideanSpace ℝ (Fin 3) :=
    fun v => mvfderiv (𝓡 2) inc v (s 0 v)
  have hw : Continuous w := by
    have h1 := ((contMDiff_coe_sphere (n := 2) (E := EuclideanSpace ℝ (Fin 3)) (m := ∞)
      ).continuous_tangentMap (by simp)).comp (hs 0)
    exact ((continuous_snd.comp (tangentBundleModelSpaceHomeomorph
      𝓘(ℝ, EuclideanSpace ℝ (Fin 3))).continuous).comp h1).congr fun v => rfl
  obtain ⟨v, hv⟩ := EuclideanSpace.exists_eq_zero_of_tangent_sphere hw fun v => by
    have hmem : w v ∈ (ℝ ∙ (v : EuclideanSpace ℝ (Fin 3)))ᗮ := by
      rw [← range_mvfderiv_subtypeVal (n := 2) v]
      exact ⟨s 0 v, rfl⟩
    exact (Submodule.mem_orthogonal_singleton_iff_inner_right).1 hmem
  exact (hli v).ne_zero 0
    (injective_mvfderiv_subtypeVal_sphere (n := 2) v (hv.trans (map_zero _).symm))

/-- The transition functions of the tautological line bundle of `ℂP¹ = OnePoint ℂ`, on `ℂ¹`. -/
noncomputable def tautologicalLineCore :
    VectorBundleCore ℂ (OnePoint ℂ) (EuclideanSpace ℂ (Fin 1)) (Fin 2) where
  baseSet := Canon.Models.TautologicalLineOnePoint.tautologicalCore.baseSet
  isOpen_baseSet := Canon.Models.TautologicalLineOnePoint.tautologicalCore.isOpen_baseSet
  indexAt := Canon.Models.TautologicalLineOnePoint.tautologicalCore.indexAt
  mem_baseSet_at := Canon.Models.TautologicalLineOnePoint.tautologicalCore.mem_baseSet_at
  coordChange i j x := Canon.Models.TautologicalLineOnePoint.tautologicalCore.coordChange i j x 1 •
    ContinuousLinearMap.id ℂ _
  coordChange_self i x hx v := by
    rw [Canon.Models.TautologicalLineOnePoint.tautologicalCore.coordChange_self i x hx 1]
    simp
  continuousOn_coordChange i j :=
    ((continuous_eval_const (F := ℂ →L[ℂ] ℂ) (1 : ℂ)).comp_continuousOn
      (Canon.Models.TautologicalLineOnePoint.tautologicalCore.continuousOn_coordChange i j)).smul
      continuousOn_const
  coordChange_comp i j k x hx v := by
    have h := Canon.Models.TautologicalLineOnePoint.tautologicalCore.coordChange_comp i j k x hx 1
    simp only [Canon.Models.TautologicalLineOnePoint.coordChange_apply] at h ⊢
    simp only [mul_one] at h ⊢
    simp only [FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.id_apply, smul_smul]
    rw [← h]

/-- The tautological line bundle of the complex projective line. -/
noncomputable def tautologicalLine : VectorBundleOfRank ℂ (OnePoint ℂ) 1 where
  E := tautologicalLineCore.Fiber

/-- The tautological line bundle of the complex projective line is not trivial. -/
theorem not_isomorphic_tautologicalLine_trivial :
    ¬ tautologicalLine.Isomorphic (VectorBundleOfRank.trivial ℂ (OnePoint ℂ) 1) := by
  intro h
  obtain ⟨s, hs, hli⟩ := (isomorphic_trivial_iff_exists_frame tautologicalLine).1 h
  let g : OnePoint ℂ → ℂ := fun x =>
    EuclideanSpace.proj (0 : Fin 1) (s 0 x : EuclideanSpace ℂ (Fin 1))
  let σ : OnePoint ℂ → TotalSpace ℂ Canon.Models.TautologicalLineOnePoint.tautologicalCore.Fiber :=
    fun x => ⟨x, g x⟩
  have hσ : Continuous σ := by
    refine continuous_iff_continuousAt.2 fun x₀ => ?_
    refine (FiberBundle.continuousAt_section ℂ
      (E := Canon.Models.TautologicalLineOnePoint.tautologicalCore.Fiber) (s := g) x₀).2 ?_
    refine ((EuclideanSpace.proj (0 : Fin 1)).continuous.continuousAt.comp
      ((FiberBundle.continuousAt_section (EuclideanSpace ℂ (Fin 1)) x₀).1
        (hs 0).continuousAt)).congr (Filter.Eventually.of_forall fun x => ?_)
    change EuclideanSpace.proj (0 : Fin 1) (tautologicalLineCore.coordChange
        (tautologicalLineCore.indexAt x) (tautologicalLineCore.indexAt x₀) x (s 0 x)) =
      Canon.Models.TautologicalLineOnePoint.tautologicalCore.coordChange _ _ x (g x)
    rw [Canon.Models.TautologicalLineOnePoint.coordChange_apply]
    simp [tautologicalLineCore, g, Canon.Models.TautologicalLineOnePoint.coordChange_apply]
    rfl
  have hg : ∀ x, g x ≠ 0 := fun x hx => (hli x).ne_zero 0 (by
    have key : ∀ v : EuclideanSpace ℂ (Fin 1), EuclideanSpace.proj (0 : Fin 1) v = 0 → v = 0 :=
      fun v hv => by
        ext i
        rw [Fin.fin_one_eq_zero i]
        exact hv
    exact key _ hx)
  refine Canon.Models.TautologicalLineOnePoint.not_exists_nonvanishing_line_section
    ⟨Canon.Models.TautologicalLineOnePoint.toLine ∘ σ,
      (continuous_snd.comp Canon.Models.TautologicalLineOnePoint.continuous_toLine).comp hσ,
      fun x => ?_, fun z => ?_, ?_⟩
  · induction x using OnePoint.rec with
    | infty =>
      simp [σ, Canon.Models.TautologicalLineOnePoint.toLine_infty, hg]
    | coe z =>
      simp [σ, Canon.Models.TautologicalLineOnePoint.toLine_coe, hg]
  · simp [σ, Canon.Models.TautologicalLineOnePoint.toLine_coe]
  · simp [σ, Canon.Models.TautologicalLineOnePoint.toLine_infty]

/-- A family of lines in `ℝ × ℝ²` that jumps from one axis to the other is not a line bundle:
its projection is not open. -/
theorem not_exists_jumpingLine :
    ¬ ∃ ξ : VectorBundleOfRank ℝ ℝ 1, ∃ H : TotalSpace (EuclideanSpace ℝ (Fin 1)) ξ.E ≃ₜ
      {x : ℝ × ℝ × ℝ // x.1 ≤ 0 ∧ x.2.2 = 0 ∨ 0 < x.1 ∧ x.2.1 = 0},
      ∀ z, (H z).1.1 = z.proj := by
  rintro ⟨ξ, H, hH⟩
  let O := H ⁻¹' {x | 1 / 2 < x.1.2.1}
  have hO : IsOpen (TotalSpace.proj '' O) :=
    (isOpenMap_proj ξ).2.1 O ((isOpen_lt continuous_const (by fun_prop)).preimage H.continuous)
  have h0 : (0 : ℝ) ∈ TotalSpace.proj '' O := by
    refine ⟨H.symm ⟨(0, 1, 0), Or.inl ⟨le_rfl, rfl⟩⟩, ?_, ?_⟩
    · change 1 / 2 < (H (H.symm _)).1.2.1
      rw [H.apply_symm_apply]
      norm_num
    · rw [← hH, H.apply_symm_apply]
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 hO 0 h0
  obtain ⟨z, hz, hzb⟩ := hb (show ε / 2 ∈ Metric.ball 0 ε by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos] <;> linarith)
  have hz' : 1 / 2 < (H z).1.2.1 := hz
  have h1 : (H z).1.1 = ε / 2 := (hH z).trans hzb
  rcases (H z).2 with ⟨hle, -⟩ | ⟨-, heq⟩
  · linarith
  · linarith

/-- The lines `{b} × ℝ` with origins at a point that jumps form no line bundle over `ℝ`: a
linear structure on the fibres alone is not enough. -/
theorem not_exists_jumpingOrigin :
    ¬ ∃ ξ : VectorBundleOfRank ℝ ℝ 1, ∃ H : TotalSpace (EuclideanSpace ℝ (Fin 1)) ξ.E ≃ₜ ℝ × ℝ,
      ∀ b, H ⟨b, 0⟩ = (b, if b ≤ 0 then 0 else 1) := by
  rintro ⟨ξ, H, hH⟩
  have hc : Continuous fun b : ℝ => (if b ≤ 0 then (0 : ℝ) else 1) :=
    ((continuous_snd.comp H.continuous).comp (continuous_zeroSection ξ)).congr fun b =>
      congrArg Prod.snd (hH b)
  obtain ⟨b, -, hb⟩ := intermediate_value_Icc zero_le_one hc.continuousOn
    (show (1 / 2 : ℝ) ∈ Icc _ _ by norm_num)
  dsimp only at hb
  split_ifs at hb <;> norm_num at hb

end Bundle.VectorBundleOfRankSanity
