/-
Tests for the holonomy representation of a path transport.
-/
import Canon.FiniteGauge.Holonomy
import Canon.Gauge.HolonomyRepresentation
import Canon.Lemmas.FiniteGauge.Classification
import Canon.Published2.LocalGauges.Transport.Sanity
import Canon.Published2.PathTransport.Holonomy
import Canon.Topology.PathTransport.Sanity

/-!
# Tests for the holonomy representation

* Examples: the flat connection `a dθ` on the circle `ℝ / ℤ` with values in the real numbers has
  the holonomy `n * a` on the loops with winding number `n`; on a path-connected space every
  homomorphism of the fundamental group is a holonomy representation.
* A path transport on a simply connected space has trivial holonomy.
* The holonomy of a principal bundle with discrete structure group, which moves the start of the
  lift of a loop to its end, is inverse to the holonomy of its path transport, which moves the end
  to the start.
* A path transport whose values are the holonomies of a smooth connection along smooth loops has the
  holonomy representation of this connection, read on the inverse classes.
* Gauge transformations and changes of the base point conjugate the holonomy, and a path transport
  on a path-connected space is determined by its holonomy up to gauge transformations.
-/

namespace Published2.PathTransport.Tests

open MulOpposite FiniteGauge

universe u v

variable {X : Type u} [TopologicalSpace X] {G : Type v} [Group G]

/-- The holonomy of the class of a loop is the transport of the loop. -/
theorem holonomy_mk (τ : PathTransport X G) {x : X} (p : Path x x) :
    holonomy τ x (op (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p))) = τ.toFun p :=
  rfl

/-- The holonomy of a loop that runs through `p` and then through `q` is the product of the
holonomies of `p` and `q` in this order. -/
theorem holonomy_trans (τ : PathTransport X G) {x : X} (p q : Path x x) :
    holonomy τ x (op (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (p.trans q)))) =
      holonomy τ x (op (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p))) *
        holonomy τ x (op (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk q))) :=
  τ.map_trans p q

/-- On a simply connected space the holonomy is trivial. -/
theorem holonomy_eq_one [SimplyConnectedSpace X] (τ : PathTransport X G) (x : X) :
    holonomy τ x = 1 := by
  ext ⟨⟨p⟩⟩
  exact (τ.map_homotopic (SimplyConnectedSpace.paths_homotopic p (.refl x))).trans (τ.map_refl x)

/-- A gauge transformation `h` conjugates the holonomy at `x` by `h x`. -/
theorem holonomy_gauge (τ : PathTransport X G) (h : X → G) (x : X)
    (γ : (FundamentalGroup X x)ᵐᵒᵖ) :
    holonomy (τ.gauge h) x γ = (h x)⁻¹ * holonomy τ x γ * h x := by
  obtain ⟨⟨p⟩⟩ := γ
  exact τ.gauge_toFun h p

/-- The holonomies at two points are conjugate by the transport of any path between them. -/
theorem holonomy_trans_trans_symm (τ : PathTransport X G) {x y : X} (q : Path x y)
    (p : Path y y) :
    holonomy τ x (op (FundamentalGroup.fromPath
      (Path.Homotopic.Quotient.mk ((q.trans p).trans q.symm)))) =
      τ.toFun q * holonomy τ y (op (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p))) *
        (τ.toFun q)⁻¹ := by
  rw [holonomy_mk, holonomy_mk, τ.toFun_trans_trans, τ.map_symm]

/-- The holonomy of a principal bundle `P` with discrete structure group at a point `e` moves `e`
to the end of the lift of a loop; it is inverse to the holonomy of the path transport of `P`, which
moves the end of the lift back to `e`. -/
theorem holonomy_toPathTransport (P : PrincipalBundleB G X) (S : ∀ x, P.proj ⁻¹' {x}) (x : X)
    (γ : FundamentalGroup X x) :
    holonomy (P.toPathTransport S) x (op γ) = (P.holonomy (S x) γ)⁻¹ := by
  obtain ⟨p⟩ := γ
  refine (P.transport_eq_iff S p _).2 ?_
  rw [op_inv, inv_smul_eq_iff]
  exact (P.op_holonomy_smul (S x) _).symm

open scoped Manifold ContDiff in
/-- **Smooth connections.**  The representation that sends a class to the holonomy of `τ` at the
inverse class is the holonomy representation of the connection `A` on the trivial bundle exactly
when the transport of every smooth loop is the path ordered exponential of `A` along it. -/
theorem hasHolonomy_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]
    {K : Submonoid 𝔸} (A : Gauge.Connection I M K) (τ : PathTransport M Kˣ) (x : M) :
    A.HasHolonomy x ((Units.coeHom K).comp
        ((holonomy τ x).comp (MulEquiv.inv' (FundamentalGroup M x)).toMonoidHom)) ↔
      ∀ γ : Path x x, ContMDiffOn 𝓘(ℝ, ℝ) I ∞ γ.extend (Set.Icc 0 1) →
        A.HasHolonomyAlong γ.extend ((τ.toFun γ : K) : 𝔸) := by
  refine forall₂_congr fun γ _ => ?_
  have h : holonomy τ x (op (FundamentalGroup.fromPath
      (Path.Homotopic.Quotient.mk γ.symm))⁻¹) = τ.toFun γ := by
    rw [op_inv, map_inv, holonomy_mk, τ.map_symm, inv_inv]
  rw [← h]
  rfl

/-- On a path-connected space every homomorphism of the fundamental group is the holonomy
representation of a path transport. -/
theorem exists_holonomy_eq [PathConnectedSpace X] (x : X)
    (φ : (FundamentalGroup X x)ᵐᵒᵖ →* G) : ∃ τ : PathTransport X G, holonomy τ x = φ := by
  obtain ⟨τ, hτ⟩ := _root_.PathTransport.exists_holonomy_eq x
    (MonoidHom.mk' (fun γ => (φ (op γ))⁻¹) fun a b => by rw [op_mul, map_mul, mul_inv_rev])
  refine ⟨τ, MonoidHom.ext ?_⟩
  rintro ⟨⟨p⟩⟩
  exact (inv_injective (hτ p)).symm

/-- On a path-connected space two path transports have conjugate holonomy representations exactly
when they differ by a gauge transformation. -/
theorem exists_conj_iff_exists_gauge [PathConnectedSpace X] (τ τ' : PathTransport X G) (x : X) :
    (∃ g : G, ∀ γ, holonomy τ' x γ = g⁻¹ * holonomy τ x γ * g) ↔ ∃ h : X → G, τ' = τ.gauge h := by
  constructor
  · rintro ⟨g, hg⟩
    obtain ⟨k, rfl⟩ := (τ.gauge fun _ => g).exists_eq_gauge_of_loops τ' x fun p =>
      (hg (op (Path.Homotopic.Quotient.mk p))).symm
    refine ⟨fun y => g * k y, _root_.PathTransport.ext' fun {y z} γ => ?_⟩
    simp only [_root_.PathTransport.gauge_toFun]
    group
  · rintro ⟨h, rfl⟩
    exact ⟨h x, holonomy_gauge τ h x⟩

/-- The flat connection `a dθ` on the circle `ℝ / ℤ` with values in the real numbers, with the
gauge `a` times a lift to the line on the complement of a point, has the holonomy `n * a` on the
loops with winding number `n`. -/
theorem exists_circle (a : ℝ) :
    ∃ A : LocalGauges ℝ (AddCircle (1 : ℝ)) (Multiplicative ℝ),
      (∀ (r : ℝ) (x : A.baseSet r), ∃ t ∈ Set.Ico r (r + 1), (t : AddCircle (1 : ℝ)) = x ∧
        A.gauge r x = Multiplicative.ofAdd (a * t)) ∧
      ∀ γ, holonomy A.transport ((0 : ℝ) : AddCircle (1 : ℝ)) (op γ) =
        Multiplicative.ofAdd ((AddCircle.fundamentalGroupEquiv 1 _ γ).toAdd * a) := by
  obtain ⟨A, h, hA⟩ := LocalGauges.Transport.Tests.exists_circle a
  refine ⟨A, h, fun γ => ?_⟩
  rw [← hA]
  have h := AddCircle.fundamentalGroupEquiv_loop 1 0
    (AddCircle.fundamentalGroupEquiv 1 ((0 : ℝ) : AddCircle (1 : ℝ)) γ).toAdd
  rw [ofAdd_toAdd, EmbeddingLike.apply_eq_iff_eq] at h
  conv_lhs => rw [← h]
  rfl

end Published2.PathTransport.Tests
