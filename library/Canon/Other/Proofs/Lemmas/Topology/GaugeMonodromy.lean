import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import Mathlib.Topology.FiberBundle.Basic
import Mathlib.Topology.Homotopy.Lifting

/-!
# Monodromy of a family of local gauges

On a space `X` let functions to a group `G`, given on the members of an open cover, be such that
any two differ by a locally constant left factor. A map `φ` along a path is parallel when near
every parameter it differs from one of these functions by a constant left factor. Parallel maps
form the lifts to a covering with fibre `G`, so their increment depends only on the homotopy class
of the path; for loops it is a homomorphism on the opposite of the fundamental group, which puts
the loop travelled first on the left.

## Main results

* `Canon.LocalGauges.eq_mul_holonomy`: the increment of any parallel map is the holonomy.
* `Canon.LocalGauges.holonomy_trans`, `Canon.LocalGauges.monodromyHom`.
-/

open Topology Filter Set

noncomputable section

namespace Canon

variable {X : Type*} [TopologicalSpace X] {G : Type*} [Group G]

/-- Functions to a group on the members of an open cover, any two differing by a locally constant
left factor. -/
structure LocalGauges (X : Type*) [TopologicalSpace X] (G : Type*) [Group G] (ι : Type*) where
  /-- The members of the cover. -/
  baseSet : ι → Set X
  isOpen_baseSet : ∀ i, IsOpen (baseSet i)
  exists_mem : ∀ x, ∃ i, x ∈ baseSet i
  /-- The gauge on a member of the cover. -/
  gauge : ι → X → G
  eventually_eq : ∀ i j, ∀ x ∈ baseSet i ∩ baseSet j,
    ∀ᶠ y in 𝓝 x, gauge i y * (gauge j y)⁻¹ = gauge i x * (gauge j x)⁻¹

namespace LocalGauges

variable {ι : Type*} (L : LocalGauges X G ι) {x y z : X}

/-- A map along a path is parallel when, near each parameter, it is a constant times a gauge. -/
def IsParallel (γ : Path x y) (φ : unitInterval → G) : Prop :=
  ∀ s, ∃ i, γ s ∈ L.baseSet i ∧
    ∀ᶠ t in 𝓝 s, φ t * (L.gauge i (γ t))⁻¹ = φ s * (L.gauge i (γ s))⁻¹

/-- A constant left factor keeps a map parallel. -/
theorem IsParallel.const_mul {γ : Path x y} {φ : unitInterval → G} (h : L.IsParallel γ φ)
    (a : G) : L.IsParallel γ fun t => a * φ t := by
  intro s
  obtain ⟨i, hi, h⟩ := h s
  exact ⟨i, hi, h.mono fun t ht => by simp only [mul_assoc, ht]⟩

/-- The covering with fibre `G` attached to the gauges, as a bundle core. -/
def core [TopologicalSpace G] [DiscreteTopology G] : FiberBundleCore ι X G where
  baseSet := L.baseSet
  isOpen_baseSet := L.isOpen_baseSet
  indexAt x := (L.exists_mem x).choose
  mem_baseSet_at x := (L.exists_mem x).choose_spec
  coordChange i j x c := c * (L.gauge i x * (L.gauge j x)⁻¹)
  coordChange_self i x _ c := by simp
  continuousOn_coordChange i j := by
    rintro ⟨x, c⟩ ⟨hx, -⟩
    refine ContinuousAt.continuousWithinAt (ContinuousAt.congr
      (continuousAt_const (y := c * (L.gauge i x * (L.gauge j x)⁻¹))) ?_)
    filter_upwards [(continuous_fst.tendsto (x, c)).eventually (L.eventually_eq i j x hx),
      (continuous_snd.tendsto (x, c)).eventually
        ((isOpen_discrete {c}).mem_nhds (mem_singleton c))] with p h1 h2
    rw [h1, show p.2 = c from h2]
  coordChange_comp i j k x _ c := by simp [mul_assoc]

section Covering

variable [TopologicalSpace G] [DiscreteTopology G]

/-- The value in `G` of a point of the covering. -/
def value (e : L.core.TotalSpace) : G :=
  HMul.hMul (α := G) e.2 (L.gauge (L.core.indexAt e.1) e.1)

/-- The point of the covering over `x` with a given value. -/
def point (x : X) (a : G) : L.core.proj ⁻¹' {x} :=
  ⟨⟨x, (a * (L.gauge (L.core.indexAt x) x)⁻¹ : G)⟩, rfl⟩

/-- The point with value `a` has value `a`. -/
theorem value_point (x : X) (a : G) : L.value (L.point x a).1 = a :=
  inv_mul_cancel_right a _

/-- A point of the covering is determined by its value. -/
theorem point_value (e : L.core.proj ⁻¹' {x}) : L.point x (L.value e.1) = e := by
  obtain ⟨⟨x', c⟩, rfl : x' = x⟩ := e
  exact Subtype.ext (congrArg (Bundle.TotalSpace.mk x') (mul_inv_cancel_right (G := G) c _))

/-- The covering is a covering map. -/
theorem isCoveringMap : IsCoveringMap L.core.proj :=
  IsFiberBundle.isCoveringMap fun x =>
    ⟨L.core.localTriv (L.core.indexAt x), L.core.mem_baseSet_at x⟩

/-- In the chart of a gauge, a point reads as its value divided by the gauge. -/
theorem localTriv_eq (i : ι) (e : L.core.TotalSpace) :
    L.core.localTriv i e = (e.1, L.value e * (L.gauge i e.1)⁻¹) := by
  rw [FiberBundleCore.localTriv_apply]
  exact Prod.ext rfl (mul_assoc (G := G) _ _ _).symm

/-- The value of a lift of a path is parallel. -/
theorem isParallel_value {γ : Path x y} {Γ : C(unitInterval, L.core.TotalSpace)}
    (h : L.core.proj ∘ Γ = γ) : L.IsParallel γ fun t => L.value (Γ t) := by
  intro s
  have hp : ∀ t, (Γ t).1 = γ t := congrFun h
  refine ⟨L.core.indexAt (γ s), L.core.mem_baseSet_at _, ?_⟩
  have hs : Γ s ∈ (L.core.localTriv (L.core.indexAt (γ s))).source := by
    rw [L.core.mem_localTriv_source, hp]
    exact L.core.mem_baseSet_at _
  have hc : ContinuousAt (fun t => (L.core.localTriv (L.core.indexAt (γ s)) (Γ t)).2) s :=
    continuousAt_snd.comp
      (((L.core.localTriv _).continuousAt hs).comp Γ.continuous.continuousAt)
  have := hc.preimage_mem_nhds ((isOpen_discrete {_}).mem_nhds (mem_singleton _))
  filter_upwards [this] with t ht
  simpa only [mem_preimage, mem_singleton_iff, L.localTriv_eq, hp] using ht

/-- The lift of a path with the values of a parallel map is continuous. -/
theorem continuous_lift {γ : Path x y} {φ : unitInterval → G} (h : L.IsParallel γ φ) :
    Continuous fun t => (L.point (γ t) (φ t)).1 := by
  refine continuous_iff_continuousAt.2 fun s => ?_
  obtain ⟨i, hi, hc⟩ := h s
  refine Bundle.Trivialization.continuousAt_of_comp_left (L.core.localTriv i)
    γ.continuous.continuousAt hi ?_
  have hfun : (L.core.localTriv i ∘ fun t => (L.point (γ t) (φ t)).1) =
      fun t => (γ t, φ t * (L.gauge i (γ t))⁻¹) := funext fun t => by
    rw [Function.comp_apply, L.localTriv_eq, L.value_point]
    rfl
  rw [hfun]
  exact γ.continuous.continuousAt.prodMk
    (ContinuousAt.congr continuousAt_const (hc.mono fun _ h => h.symm))

/-- Monodromy of the covering carries the value at the start of a parallel map to the value at
its end. -/
theorem monodromy_point {γ : Path x y} {φ : unitInterval → G} (h : L.IsParallel γ φ) :
    L.isCoveringMap.monodromy (.mk γ) (L.point x (φ 0)) = L.point y (φ 1) := by
  refine Subtype.ext ?_
  have hlift : (fun t => (L.point (γ t) (φ t)).1) =
      L.isCoveringMap.liftPath γ (L.point x (φ 0)).1 (γ.source.trans rfl) := by
    rw [L.isCoveringMap.eq_liftPath_iff]
    refine ⟨L.continuous_lift h, rfl, ?_⟩
    rw [γ.source]
  show L.isCoveringMap.liftPath γ (L.point x (φ 0)).1 _ 1 = _
  rw [← congrFun hlift 1, γ.target]

end Covering

/-- The holonomy along a class of paths: the value at the end of the parallel map that starts at
`1`. -/
def holonomy (q : Path.Homotopic.Quotient x y) : G :=
  letI : TopologicalSpace G := ⊥
  haveI : DiscreteTopology G := ⟨rfl⟩
  L.value (L.isCoveringMap.monodromy q (L.point x 1)).1

/-- A parallel map grows by the holonomy of its path. -/
theorem eq_mul_holonomy {γ : Path x y} {φ : unitInterval → G} (h : L.IsParallel γ φ) :
    φ 1 = φ 0 * L.holonomy (.mk γ) := by
  let : TopologicalSpace G := ⊥
  have : DiscreteTopology G := ⟨rfl⟩
  have := L.monodromy_point (h.const_mul L (φ 0)⁻¹)
  simp only [inv_mul_cancel] at this
  simp only [holonomy, this, L.value_point, mul_inv_cancel_left]

/-- Every path carries a parallel map with any given start. -/
theorem exists_isParallel (γ : Path x y) (a : G) :
    ∃ φ, L.IsParallel γ φ ∧ φ 0 = a := by
  let : TopologicalSpace G := ⊥
  have : DiscreteTopology G := ⟨rfl⟩
  refine ⟨_, L.isParallel_value
    (L.isCoveringMap.liftPath_lifts γ (L.point x a).1 (γ.source.trans rfl)), ?_⟩
  rw [IsCoveringMap.liftPath_zero, L.value_point]

/-- Holonomy of a composite path, the first factor on the left. -/
theorem holonomy_trans (p : Path.Homotopic.Quotient x y) (q : Path.Homotopic.Quotient y z) :
    L.holonomy (p.trans q) = L.holonomy p * L.holonomy q := by
  let : TopologicalSpace G := ⊥
  have : DiscreteTopology G := ⟨rfl⟩
  induction q using Path.Homotopic.Quotient.ind with | mk δ =>
  obtain ⟨φ, hφ, h0⟩ := L.exists_isParallel δ (L.holonomy p)
  rw [← h0, ← L.eq_mul_holonomy hφ, holonomy, IsCoveringMap.monodromy_trans_apply,
    ← L.point_value (L.isCoveringMap.monodromy p (L.point x 1))]
  change L.value (L.isCoveringMap.monodromy _ (L.point y (L.holonomy p))).1 = _
  rw [← h0, L.monodromy_point hφ, L.value_point]

/-- The constant path has trivial holonomy. -/
theorem holonomy_refl : L.holonomy (Path.Homotopic.Quotient.refl x) = 1 := by
  let : TopologicalSpace G := ⊥
  have : DiscreteTopology G := ⟨rfl⟩
  simp only [holonomy, IsCoveringMap.monodromy_refl, id, L.value_point]

/-- The monodromy on loops at `x`, as a homomorphism on the opposite of the fundamental group:
in a product the loop travelled first is on the left. -/
def monodromyHom (x : X) : (FundamentalGroup X x)ᵐᵒᵖ →* G where
  toFun p := L.holonomy p.unop.toPath
  map_one' := L.holonomy_refl
  map_mul' p q := by
    rw [MulOpposite.unop_mul]
    exact L.holonomy_trans _ _

end LocalGauges

end Canon
