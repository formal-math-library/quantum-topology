/-
Tests for path transports.
-/
import Canon.Topology.PathTransport
import Canon.Lemmas.Covering.FiniteGeneration
import Canon.Lemmas.Covering.Transport
import Canon.Lemmas.Covering.TransportCochain
import Canon.Lemmas.FiniteGauge.CharClass
import Canon.Lemmas.FundamentalGroup.Circle
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.CategoryTheory.SingleObj

/-!
# Tests for path transports

* Examples: the trivial transport; the transports `(h x)⁻¹ * h y` of a function `h`, which are
  the transports of the trivial bundle; the transport of any principal bundle with a point
  chosen in every fibre; a transport with any given holonomy on a path-connected space; on
  the circle, a transport with any given value on the loop that runs once around.
* Not an example: a constant other than `1`.
* The source's setting: on a manifold, and on every locally path-connected and semilocally
  simply connected space, every path transport is the transport of a covering with group `G`
  with a point chosen in every fibre.
* The path transports are the functors from Mathlib's fundamental groupoid to the group.
* Properties: constant paths go to `1` and reversed paths to the inverse; on a simply connected
  space the transport depends on the end points only, so that every transport is the
  transport of a function; the inverses of the transports of the loops at a point form a
  homomorphism of the fundamental group, the holonomy; on a path-connected space, two
  transports with the same holonomy differ by a gauge transformation; a change of the chosen
  points of a bundle is a gauge transformation of the transport.
-/

namespace PathTransport

section Tests

universe u v

variable {X : Type u} [TopologicalSpace X] {G : Type v} [Group G]

/-- The trivial transport is a path transport: every path goes to `1`. -/
theorem exists_toFun_eq_one :
    ∃ τ : PathTransport X G, ∀ {x y : X} (γ : Path x y), τ.toFun γ = 1 :=
  ⟨⟨fun _ => 1, fun _ _ => (mul_one 1).symm, fun _ => rfl⟩, fun _ => rfl⟩

/-- For every function `h` from the space to the group, `(h x)⁻¹ * h y` on the paths from `x`
to `y` is a path transport: the transport of the trivial bundle with the points `h`. -/
theorem exists_toFun_eq_inv_mul (h : X → G) :
    ∃ τ : PathTransport X G, ∀ {x y : X} (γ : Path x y), τ.toFun γ = (h x)⁻¹ * h y :=
  ⟨⟨fun {x y} _ => (h x)⁻¹ * h y, fun _ _ => by group, fun _ => rfl⟩, fun _ => rfl⟩

/-- The transport of a constant path is `1`. -/
theorem toFun_refl (τ : PathTransport X G) (x : X) : τ.toFun (Path.refl x) = 1 :=
  τ.map_refl x

/-- No path transport is constant with a value other than `1`. -/
theorem not_exists_toFun_eq_const [Nonempty X] {g : G} (hg : g ≠ 1) :
    ¬ ∃ τ : PathTransport X G, ∀ {x y : X} (γ : Path x y), τ.toFun γ = g := by
  rintro ⟨τ, h⟩
  obtain ⟨x⟩ := ‹Nonempty X›
  exact hg ((h (Path.refl x)).symm.trans (τ.map_refl x))

/-- The transport of the reversed path is the inverse. -/
theorem map_symm (τ : PathTransport X G) {x y : X} (γ : Path x y) :
    τ.toFun γ.symm = (τ.toFun γ)⁻¹ := by
  rw [eq_inv_iff_mul_eq_one, ← τ.map_trans,
    τ.map_homotopic ⟨(Path.Homotopy.reflSymmTrans γ).symm⟩, τ.map_refl]

/-- The transport of three paths in a row is the product in their order. -/
theorem toFun_trans_trans (τ : PathTransport X G) {x y z t : X} (γ : Path x y) (γ' : Path y z)
    (γ'' : Path z t) :
    τ.toFun ((γ.trans γ').trans γ'') = τ.toFun γ * τ.toFun γ' * τ.toFun γ'' := by
  rw [τ.map_trans, τ.map_trans]

/-- On a simply connected space the transport of a path depends on its end points only. -/
theorem toFun_eq_of_simplyConnectedSpace [SimplyConnectedSpace X] (τ : PathTransport X G)
    {x y : X} (γ γ' : Path x y) : τ.toFun γ = τ.toFun γ' :=
  τ.map_homotopic (SimplyConnectedSpace.paths_homotopic γ γ')

/-- On a simply connected space every path transport is the transport `(h x)⁻¹ * h y` of a
function `h`: every bundle is trivial. -/
theorem exists_toFun_eq_inv_mul_of_simplyConnectedSpace [SimplyConnectedSpace X]
    (τ : PathTransport X G) :
    ∃ h : X → G, ∀ {x y : X} (γ : Path x y), τ.toFun γ = (h x)⁻¹ * h y := by
  obtain ⟨x₀⟩ : Nonempty X := inferInstance
  refine ⟨fun x => τ.toFun (PathConnectedSpace.somePath x₀ x), fun {x y} γ => ?_⟩
  rw [eq_inv_mul_iff_mul_eq, ← τ.map_trans]
  exact toFun_eq_of_simplyConnectedSpace τ _ _

open CategoryTheory in
/-- The path transports are the functors from Mathlib's fundamental groupoid to the group, taken as
a category with one object: the functor sends a path to the inverse of its transport, as the
composite of `g` and `h` in that category is `h * g`. -/
theorem exists_equiv_functor (X : Type u) [TopologicalSpace X] (G : Type v) [Group G] :
    ∃ e : PathTransport X G ≃ (FundamentalGroupoid X ⥤ SingleObj G),
      ∀ (τ : PathTransport X G) {x y : X} (γ : Path x y),
        (e τ).map (FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk γ)) =
          (τ.toFun γ)⁻¹ := by
  refine ⟨⟨fun τ => ⟨fun _ => SingleObj.star G, fun q => (Quotient.lift (fun p => τ.toFun p)
      (fun _ _ h => τ.map_homotopic h) q : G)⁻¹, fun x => inv_eq_one.2 (τ.map_refl x.as), ?_⟩,
    fun F => ⟨fun γ => (F.map (FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk γ)) : G)⁻¹,
      fun γ γ' => ?_, fun h => ?_⟩, fun τ => ext' fun _ => inv_inv _, fun F => ?_⟩,
    fun τ _ _ γ => rfl⟩
  · rintro x y z ⟨p⟩ ⟨q⟩
    exact (congrArg _ (τ.map_trans p q)).trans (mul_inv_rev _ _)
  · exact (congrArg _ (F.map_comp (FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk γ))
      (FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk γ')))).trans (mul_inv_rev _ _)
  · exact congrArg (fun q => (F.map (FundamentalGroupoid.fromPath q) : G)⁻¹) (Quotient.sound h)
  · refine Functor.hext (fun _ => rfl) fun x y q => heq_of_eq ?_
    obtain ⟨p⟩ := q
    exact inv_inv (F.map _ : G)

/-- The inverses of the transports of the loops at a point form a homomorphism from the
fundamental group to the group, the holonomy: Mathlib's product of two classes of loops runs
through the second loop first. -/
theorem exists_monoidHom_fundamentalGroup (τ : PathTransport X G) (x : X) :
    ∃ φ : FundamentalGroup X x →* G, ∀ p : Path x x,
      φ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p)) = (τ.toFun p)⁻¹ := by
  let L : Path.Homotopic.Quotient x x → G :=
    Quotient.lift (fun p : Path x x => τ.toFun p) fun _ _ h => τ.map_homotopic h
  have hL : ∀ q q' : Path.Homotopic.Quotient x x, L (q.trans q') = L q * L q' := by
    intro q q'
    induction q using Path.Homotopic.Quotient.ind with | mk p =>
    induction q' using Path.Homotopic.Quotient.ind with | mk p' =>
    exact τ.map_trans p p'
  refine ⟨⟨⟨fun a => (L (FundamentalGroup.toPath a))⁻¹, ?_⟩, fun a b => ?_⟩, fun p => rfl⟩
  · change (τ.toFun (Path.refl x))⁻¹ = 1
    rw [τ.map_refl, inv_one]
  · change (L ((FundamentalGroup.toPath b).trans (FundamentalGroup.toPath a)))⁻¹ = _
    rw [hL, mul_inv_rev]

/-- On a path-connected space every homomorphism from the fundamental group to the group is
the holonomy of a path transport. -/
theorem exists_holonomy_eq [PathConnectedSpace X] (x : X) (φ : FundamentalGroup X x →* G) :
    ∃ τ : PathTransport X G, ∀ p : Path x x,
      φ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p)) = (τ.toFun p)⁻¹ := by
  let β : FundamentalGroup X x →* Gᵐᵒᵖ := (MulEquiv.inv' G).toMonoidHom.comp φ
  let c : Path.Homotopic.Quotient x x :=
    Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath x x)
  refine ⟨(ofMonoidHom β).gauge fun _ => loopValue β c, fun p => ?_⟩
  have h : ((ofMonoidHom β).gauge fun _ => loopValue β c).toFun p =
      loopValue β (Path.Homotopic.Quotient.mk p) := by
    change (loopValue β c)⁻¹ * loopValue β (c.trans ((Path.Homotopic.Quotient.mk p).trans c.symm))
      * loopValue β c = _
    rw [loopValue_trans, loopValue_trans, loopValue_symm]
    group
  rw [h]
  change _ = ((φ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p)))⁻¹)⁻¹
  rw [inv_inv]

/-- The bundles over the circle: for every element `g` of a group there is a path transport
on the circle `ℝ / ℤ` whose transport of the loop that runs once around the circle is `g`. -/
theorem exists_toFun_loop_eq (g : G) :
    ∃ τ : PathTransport (AddCircle (1 : ℝ)) G, τ.toFun (AddCircle.loop 1 0 1) = g := by
  have : Fact ((0 : ℝ) < 1) := ⟨one_pos⟩
  obtain ⟨τ, hτ⟩ := exists_holonomy_eq (G := G) ((0 : ℝ) : AddCircle (1 : ℝ))
    ((zpowersHom G g⁻¹).comp (AddCircle.fundamentalGroupEquiv 1 _).toMonoidHom)
  refine ⟨τ, ?_⟩
  have h := hτ (AddCircle.loop 1 0 1)
  rw [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, AddCircle.fundamentalGroupEquiv_loop] at h
  simpa using h.symm

/-- A path transport on the circle need not be trivial on loops: the transport is not a
function of the end points of a path alone. -/
theorem exists_toFun_loop_ne_one {g : G} (hg : g ≠ 1) :
    ∃ τ : PathTransport (AddCircle (1 : ℝ)) G, τ.toFun (AddCircle.loop 1 0 1) ≠ 1 := by
  obtain ⟨τ, hτ⟩ := exists_toFun_loop_eq g
  exact ⟨τ, by rw [hτ]; exact hg⟩

/-- On a path-connected space, two path transports with the same transports of the loops at
one point differ by a gauge transformation: a bundle is determined by its holonomy. -/
theorem exists_eq_gauge_of_loops [PathConnectedSpace X] (τ τ' : PathTransport X G) (x₀ : X)
    (h : ∀ p : Path x₀ x₀, τ.toFun p = τ'.toFun p) : ∃ k : X → G, τ' = τ.gauge k := by
  refine ⟨fun x => (τ.toFun (PathConnectedSpace.somePath x₀ x))⁻¹ *
    τ'.toFun (PathConnectedSpace.somePath x₀ x), ext' fun {x y} γ => ?_⟩
  have key := h (((PathConnectedSpace.somePath x₀ x).trans γ).trans
    (PathConnectedSpace.somePath x₀ y).symm)
  rw [toFun_trans_trans, toFun_trans_trans, map_symm, map_symm] at key
  rw [gauge_toFun]
  have key' : τ.toFun γ = (τ.toFun (PathConnectedSpace.somePath x₀ x))⁻¹ *
      (τ'.toFun (PathConnectedSpace.somePath x₀ x) * τ'.toFun γ *
        (τ'.toFun (PathConnectedSpace.somePath x₀ y))⁻¹) *
      τ.toFun (PathConnectedSpace.somePath x₀ y) := by
    rw [← key]
    group
  rw [key']
  group

/-- A gauge transformation is a natural transformation between the two functors on paths: the
function `h` intertwines the transport and its gauge transform. -/
theorem mul_gauge_toFun (τ : PathTransport X G) (h : X → G) {x y : X} (γ : Path x y) :
    h x * (τ.gauge h).toFun γ = τ.toFun γ * h y := by
  rw [gauge_toFun, mul_assoc, mul_inv_cancel_left]

/-- Gauge equivalence is the existence of a natural transformation: two path transports are
gauge transforms of each other exactly when some function intertwines them. -/
theorem eq_gauge_iff (τ τ' : PathTransport X G) (h : X → G) :
    τ' = τ.gauge h ↔ ∀ {x y : X} (γ : Path x y), h x * τ'.toFun γ = τ.toFun γ * h y := by
  constructor
  · rintro rfl x y γ
    exact mul_gauge_toFun τ h γ
  · intro H
    refine ext' fun {x y} γ => ?_
    rw [gauge_toFun, mul_assoc, ← H γ, inv_mul_cancel_left]

/-- A gauge transformation by a function which is constant on a path-connected space, with a
value that commutes with all transports, changes nothing. -/
theorem gauge_const_eq_self (τ : PathTransport X G) (c : G)
    (hc : ∀ {x y : X} (γ : Path x y), c * τ.toFun γ = τ.toFun γ * c) :
    τ.gauge (fun _ => c) = τ := by
  refine ext' fun {x y} γ => ?_
  rw [gauge_toFun, mul_assoc, ← hc γ, inv_mul_cancel_left]

/-- The transport of a principal bundle with a point chosen in every fibre is a path
transport. -/
theorem exists_toFun_eq_transport (P : FiniteGauge.PrincipalBundleB G X)
    (S : ∀ x, P.proj ⁻¹' {x}) :
    ∃ τ : PathTransport X G, ∀ {x y : X} (γ : Path x y), τ.toFun γ = P.transport S γ :=
  ⟨P.toPathTransport S, fun _ => rfl⟩

/-- Two choices of the points in the fibres of a principal bundle give path transports which
differ by a gauge transformation. -/
theorem exists_toPathTransport_eq_gauge (P : FiniteGauge.PrincipalBundleB G X)
    (S S' : ∀ x, P.proj ⁻¹' {x}) :
    ∃ h : X → G, P.toPathTransport S' = (P.toPathTransport S).gauge h := by
  obtain ⟨h, rfl⟩ := P.exists_eq_smul S S'
  exact ⟨h, P.toPathTransport_smul S h⟩

/-- Every path transport on a locally path-connected and semilocally simply connected space is
the transport of a covering with group `G`, the quotient by a free action of `G`, for a choice
of a point in every fibre. -/
theorem exists_pathTransport_eq [LocallyPathConnectedSpace X] (hX : SemilocallySimplyConnected X)
    (τ : PathTransport X G) :
    ∃ (E : Type (max u v)) (_ : TopologicalSpace E) (_ : MulAction G E) (p : E → X)
      (hp : IsQuotientCoveringMap p G) (S : ∀ x, p ⁻¹' {x}), hp.pathTransport S = τ := by
  refine ⟨τ.Cover, inferInstance, inferInstance, Cover.base, Cover.isQuotientCoveringMap_base hX,
    fun x => ⟨⟨x, 1⟩, rfl⟩, ext' fun {x y} γ => ?_⟩
  change (Cover.isQuotientCoveringMap_base hX).fiberEquivGroup _ _ = _
  rw [(Cover.isQuotientCoveringMap_base hX).fiberEquivGroup_eq_iff, Cover.monodromy_mk hX]
  ext
  · rfl
  · change (1 : G) * τ.toFun γ = τ.toFun γ * 1
    rw [one_mul, mul_one]

/-- The source's setting: every path transport on a manifold without boundary, a space
modelled on a real normed space, is the transport of a covering with group `G` over the
manifold for a choice of a point in every fibre. -/
theorem exists_pathTransport_eq_of_chartedSpace (E : Type*) [NormedAddCommGroup E]
    [NormedSpace ℝ E] [ChartedSpace E X] (τ : PathTransport X G) :
    ∃ (P : Type (max u v)) (_ : TopologicalSpace P) (_ : MulAction G P) (p : P → X)
      (hp : IsQuotientCoveringMap p G) (S : ∀ x, p ⁻¹' {x}), hp.pathTransport S = τ :=
  haveI : LocallyPathConnectedSpace X := ChartedSpace.locallyPathConnectedSpace E X
  exists_pathTransport_eq (ChartedSpace.semilocallySimplyConnected E X) τ

end Tests

end PathTransport
