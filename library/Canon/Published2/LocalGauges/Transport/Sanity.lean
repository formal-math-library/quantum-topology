/-
Tests for the parallel transport of a flat structure given by local gauges.
-/
import Canon.Published2.LocalGauges.Transport
import Canon.Lemmas.Links2.LocalGauges.Bundle
import Canon.Lemmas.Links2.LocalGauges.Circle
import Canon.Lemmas.FundamentalGroup.Circle
import Canon.Lemmas.FiniteGauge.CharClass
import Canon.Lemmas.Covering.SublevelPotential

/-!
# Tests for the parallel transport of a flat structure

* Values: for pure gauge `g` the transport from `x` to `y` is `(g x)⁻¹ * g y`; for the connection
  `dx` on the line it is `y - x`; for the connection `a dθ` on the circle `ℝ / ℤ` the loop that
  runs `n` times around has the transport `n * a`.
* The transport does not depend on the choice of a parallel section.
* The transport is that of the principal bundle with discrete structure group that the gauges
  describe, and on a locally path-connected and semilocally simply connected space every path
  transport is the transport of local gauges.
* The transport is compatible with pullbacks, products and powers.
* On a simply connected and locally path-connected space there is a flat section.
-/

namespace Published2.LocalGauges.Transport.Tests

open Set Topology unitInterval MulOpposite FiniteGauge

universe u v w

variable {ι : Type w} {X : Type u} [TopologicalSpace X] {G : Type v} [Group G]

/-- The transport is given by every parallel section along the path. -/
theorem transport_eq {A : LocalGauges ι X G} {x y : X} {γ : Path x y} {s : I → G}
    (hs : A.IsParallel γ s) : A.transport.toFun γ = (s 0)⁻¹ * s 1 :=
  (A.exists_isParallel γ).choose_spec.inv_mul_eq hs (.refl γ)

/-- The parallel section with value `1` at the start has the transport as its value at the
end. -/
theorem transport_eq_apply_one {A : LocalGauges ι X G} {x y : X} {γ : Path x y} {s : I → G}
    (hs : A.IsParallel γ s) (h : s 0 = 1) : A.transport.toFun γ = s 1 := by
  rw [transport_eq hs, h, inv_one, one_mul]

/-- The transport of a pullback is the transport of the image of the path. -/
theorem transport_pullback {Y : Type*} [TopologicalSpace Y] (A : LocalGauges ι X G) (f : C(Y, X))
    {x y : Y} (γ : Path x y) :
    (A.pullback f).transport.toFun γ = A.transport.toFun (γ.map f.continuous) := by
  obtain ⟨s, hs⟩ := A.exists_isParallel (γ.map f.continuous)
  rw [transport_eq hs]
  exact transport_eq hs

/-- With a flat section `g`, the transport from `x` to `y` is `(g x)⁻¹ * g y`. -/
theorem transport_eq_of_isFlatSection {A : LocalGauges ι X G} {g : X → G} (hg : A.IsFlatSection g)
    {x y : X} (γ : Path x y) : A.transport.toFun γ = (g x)⁻¹ * g y := by
  have h : A.IsParallel γ fun t => g (γ t) := fun i => by
    have h := (hg i).comp_continuous (f := fun t : γ ⁻¹' A.baseSet i => ⟨γ t, t.2⟩) (by fun_prop)
    exact h
  rw [transport_eq h, γ.source, γ.target]

/-- Along a path inside a member of the cover with the gauge `g`, the transport from `x` to `y` is
`(g x)⁻¹ * g y`. -/
theorem transport_eq_of_forall_mem (A : LocalGauges ι X G) (i : ι) {x y : X} (γ : Path x y)
    (hx : x ∈ A.baseSet i) (hy : y ∈ A.baseSet i) (hγ : ∀ t, γ t ∈ A.baseSet i) :
    A.transport.toFun γ = (A.gauge i ⟨x, hx⟩)⁻¹ * A.gauge i ⟨y, hy⟩ := by
  have h : A.IsParallel γ fun t => A.gauge i ⟨γ t, hγ t⟩ := fun j => by
    have h := (A.isLocallyConstant i j).comp_continuous
      (f := fun t : γ ⁻¹' A.baseSet j => ⟨γ t, hγ t, t.2⟩) (by fun_prop)
    exact h
  rw [transport_eq h]
  congr 4
  · exact γ.source
  · exact γ.target

/-- The connection `dx` on the real line with values in the real numbers has the transport
`y - x` from `x` to `y`. -/
theorem exists_line : ∃ A : LocalGauges Unit ℝ (Multiplicative ℝ),
    (∀ x, A.gauge () x = Multiplicative.ofAdd (x : ℝ)) ∧
    ∀ (x y : ℝ) (γ : Path x y), A.transport.toFun γ = Multiplicative.ofAdd (y - x) := by
  let A : LocalGauges Unit ℝ (Multiplicative ℝ) :=
    { baseSet := fun _ => univ
      isOpen_baseSet := fun _ => isOpen_univ
      exists_mem_baseSet := fun _ => ⟨(), trivial⟩
      gauge := fun _ x => Multiplicative.ofAdd (x : ℝ)
      isLocallyConstant := fun _ _ => by
        simp only [mul_inv_cancel]
        exact IsLocallyConstant.const 1 }
  refine ⟨A, fun _ => rfl, fun x y γ => ?_⟩
  have h : A.IsFlatSection fun x : ℝ => Multiplicative.ofAdd x := fun i => by
    have h : IsLocallyConstant fun _ : A.baseSet i => (1 : Multiplicative ℝ) :=
      IsLocallyConstant.const 1
    refine (congrArg IsLocallyConstant (funext fun x => ?_)).mpr h
    exact mul_inv_cancel _
  rw [transport_eq_of_isFlatSection h, ← ofAdd_neg, ← ofAdd_add, neg_add_eq_sub]

/-- The connection `a dθ` on the circle `ℝ / ℤ` with values in the real numbers: on the
complement of a point the gauge is `a` times a lift to the line, and the loop that runs `n` times
around the circle has the transport `n * a`. -/
theorem exists_circle (a : ℝ) :
    ∃ A : LocalGauges ℝ (AddCircle (1 : ℝ)) (Multiplicative ℝ),
      (∀ (r : ℝ) (x : A.baseSet r), ∃ t ∈ Ico r (r + 1), (t : AddCircle (1 : ℝ)) = x ∧
        A.gauge r x = Multiplicative.ofAdd (a * t)) ∧
      ∀ n : ℤ, A.transport.toFun (AddCircle.loop 1 0 n) = Multiplicative.ofAdd (n * a) := by
  have hD : ∀ t : ℝ, Multiplicative.ofAdd (a * (t + 1)) =
      Multiplicative.ofAdd a * Multiplicative.ofAdd (a * t) := fun t => by
    rw [← ofAdd_add]
    congr 1
    ring
  refine ⟨circle (fun t => Multiplicative.ofAdd (a * t)) (Multiplicative.ofAdd a) hD,
    fun r x => ⟨AddCircle.equivIco 1 r x, (AddCircle.equivIco 1 r x).2,
      AddCircle.coe_equivIco, rfl⟩, fun n => ?_⟩
  rw [transport_eq (circle_isParallel (D := fun t => Multiplicative.ofAdd (a * t)) hD
    (AddCircle.loop 1 0 n) ⟨fun t => 0 + n * t * 1, by fun_prop⟩ fun t => rfl), ← ofAdd_neg,
    ← ofAdd_add]
  congr 1
  simp [mul_comm]

/-- On the circle there is a flat structure with any given holonomy: for every element `c` of a
group, one for which the loop that runs once around the circle has the transport `c`. -/
theorem exists_transport_loop_eq (c : G) : ∃ A : LocalGauges ℝ (AddCircle (1 : ℝ)) G,
    A.transport.toFun (AddCircle.loop 1 0 1) = c := by
  have hD : ∀ t : ℝ, c ^ ⌊t + 1⌋ = c * c ^ ⌊t⌋ := fun t => by
    rw [Int.floor_add_one, zpow_add_one, (Commute.self_zpow c ⌊t⌋).eq]
  refine ⟨circle (fun t => c ^ ⌊t⌋) c hD, ?_⟩
  rw [transport_eq (circle_isParallel hD (AddCircle.loop 1 0 1)
    ⟨fun t => 0 + (1 : ℤ) * t * 1, by fun_prop⟩ fun t => rfl)]
  simp

/-- If the gauges `g` describe the principal bundle `P` with a point `S x` chosen in every fibre,
so that the points `S x · (g x)⁻¹` form continuous local sections, the transport is that of the
bundle for the chosen points. -/
theorem transport_eq_toPathTransport (A : LocalGauges ι X G) (P : PrincipalBundleB G X)
    (S : ∀ x, P.proj ⁻¹' {x})
    (hA : ∀ i, Continuous fun x : A.baseSet i => op (A.gauge i x)⁻¹ • (S x : P.TotalSpace)) :
    A.transport = P.toPathTransport S := by
  refine PathTransport.ext' fun {x y} γ => ?_
  obtain ⟨s, hs⟩ := A.exists_isParallel γ
  have hΓ := (isFlatSection_pullback_iff_continuous γ.toContinuousMap s hA).1 hs
  have hP := P.isQuotientCoveringMap
  have h1 := hP.isCoveringMap.monodromy_mk_eq_of_lift γ
    ⟨op (s 0)⁻¹ • (S x : P.TotalSpace), (hP.map_smul _).trans (S x).2⟩ hΓ
    (fun t => (hP.map_smul _).trans (S (γ t)).2) (by
      change op (s 0)⁻¹ • (S (γ 0) : P.TotalSpace) = op (s 0)⁻¹ • (S x : P.TotalSpace)
      rw [γ.source])
  rw [hP.monodromy_smul (Path.Homotopic.Quotient.mk γ) (S x) (op (s 0)⁻¹)] at h1
  have h2 : op (s 0)⁻¹ • (hP.isCoveringMap.monodromy (Path.Homotopic.Quotient.mk γ) (S x) :
      P.TotalSpace) = op (s 1)⁻¹ • (S y : P.TotalSpace) := by
    rw [h1]
    change op (s 1)⁻¹ • (S (γ 1) : P.TotalSpace) = op (s 1)⁻¹ • (S y : P.TotalSpace)
    rw [γ.target]
  rw [transport_eq hs, P.toPathTransport_toFun, eq_comm, P.transport_eq_iff]
  rw [op_mul, mul_smul, h2, ← mul_smul, ← op_mul, inv_mul_cancel, op_one, one_smul]

/-- On a locally path-connected and semilocally simply connected space, such as a manifold, every
path transport is the transport of local gauges. -/
theorem exists_transport_eq [LocallyPathConnectedSpace X] (hX : SemilocallySimplyConnected X)
    (τ : PathTransport X G) : ∃ A : LocalGauges X X G, A.transport = τ := by
  choose U hU u hu using τ.exists_isPotentialOn_of_semilocallySimplyConnected hX
  let A : LocalGauges X X G :=
    { baseSet := fun i => interior (U i)
      isOpen_baseSet := fun _ => isOpen_interior
      exists_mem_baseSet := fun x => ⟨x, mem_interior_iff_mem_nhds.2 (hU x)⟩
      gauge := fun i x => u i x
      isLocallyConstant := fun i j => by
        refine (IsLocallyConstant.iff_eventually_eq _).2 fun x => ?_
        have hx := pathComponentIn_mem_nhds ((isOpen_interior.inter isOpen_interior).mem_nhds x.2)
        filter_upwards [continuous_subtype_val.continuousAt.preimage_mem_nhds hx] with y ⟨γ, hγ⟩
        have h := (hu i γ fun t => interior_subset (hγ t).1).symm.trans
          (hu j γ fun t => interior_subset (hγ t).2)
        change u i y * (u j y)⁻¹ = u i x * (u j x)⁻¹
        rw [inv_mul_eq_iff_eq_mul] at h
        rw [h]
        group }
  refine ⟨A, PathTransport.ext' fun {x y} γ => PathTransport.eq_of_forall_nhds _ _ (fun i =>
    ⟨interior (U i), isOpen_interior.mem_nhds (mem_interior_iff_mem_nhds.2 (hU i)),
      fun a b γ hγ => ?_⟩) γ⟩
  rw [hu i γ fun t => interior_subset (hγ t)]
  exact transport_eq_of_forall_mem A i γ (by simpa using hγ 0) (by simpa using hγ 1) hγ

/-- On a simply connected and locally path-connected space every flat structure is trivial: it has
a flat section. -/
theorem exists_isFlatSection [SimplyConnectedSpace X] [LocallyPathConnectedSpace X]
    (A : LocalGauges ι X G) : ∃ s, A.IsFlatSection s := by
  obtain ⟨x₀⟩ : Nonempty X := inferInstance
  refine ⟨fun x => A.transport.toFun (PathConnectedSpace.somePath x₀ x),
    A.isFlatSection_of_eventually fun x => ?_⟩
  obtain ⟨i, hi⟩ := A.exists_mem_baseSet x
  refine ⟨i, hi, Filter.eventually_of_mem
    (pathComponentIn_mem_nhds ((A.isOpen_baseSet i).mem_nhds hi)) ?_⟩
  rintro y ⟨γ, hγ⟩
  have hy : y ∈ A.baseSet i := by simpa using hγ 1
  refine ⟨hy, ?_⟩
  rw [A.transport.map_homotopic (SimplyConnectedSpace.paths_homotopic
    (PathConnectedSpace.somePath x₀ y) ((PathConnectedSpace.somePath x₀ x).trans γ)),
    A.transport.map_trans, transport_eq_of_forall_mem A i γ hi hy hγ]
  group

section Comm

variable {κ : Type*} {H : Type v} [CommGroup H]

/-- The transport of a product of flat structures is the product of the transports. -/
theorem transport_mul (A : LocalGauges ι X H) (B : LocalGauges κ X H) {x y : X} (γ : Path x y) :
    (A.mul B).transport.toFun γ = A.transport.toFun γ * B.transport.toFun γ := by
  obtain ⟨s, hs⟩ := A.exists_isParallel γ
  obtain ⟨s', hs'⟩ := B.exists_isParallel γ
  have h : (A.mul B).IsParallel γ (s * s') := IsFlatSection.mul hs hs'
  rw [transport_eq h, transport_eq hs, transport_eq hs', Pi.mul_apply, Pi.mul_apply, mul_inv,
    mul_mul_mul_comm]

/-- The transport of a power of a flat structure is the power of the transport. -/
theorem transport_zpow (A : LocalGauges ι X H) (n : ℤ) {x y : X} (γ : Path x y) :
    (A.zpow n).transport.toFun γ = A.transport.toFun γ ^ n := by
  obtain ⟨s, hs⟩ := A.exists_isParallel γ
  have h : (A.zpow n).IsParallel γ (s ^ n) := IsFlatSection.zpow hs n
  rw [transport_eq h, transport_eq hs, Pi.pow_apply, Pi.pow_apply, mul_zpow, inv_zpow]

end Comm

end Published2.LocalGauges.Transport.Tests
