import Canon.Topology.FibersOverCircle
import Canon.Lemmas.Topology.CircleBundle
import Canon.Lemmas.Topology.CircleClass
import Canon.Lemmas.FundamentalGroup.Product
import Canon.Lemmas.FundamentalGroup.Sphere
import Canon.Lemmas.Topology.MappingTorus.Quotient
import Canon.Lemmas.Topology.MappingTorus.Bundle
import Canon.Lemmas.Topology.CircleWhisker

/-!
# Tests for the winding number and for fibrations over the circle

The first part pins `Circle.windingNumber`: its defining property, its value on explicit
loops (which fixes the orientation convention), bijectivity, and the effect of the power maps
of the circle.  Examples are stated with explicit spaces, loops and maps; the objects of the
lemma library appear in the proofs only.

The second part tests `Topology.FibersOverCircle`:

* equivalent wordings: with an abstract fibre, and in terms of the homotopy class of maps to
  the circle that the class determines;
* properties: a realising map is surjective and open with homeomorphic fibres; the notion does
  not depend on the base point, is invariant under homeomorphisms and under `φ ↦ φ⁻¹`;
* examples: product bundles `S¹ × F → S¹`, the power maps of the circle, the real line, and
  every mapping torus (for instance that of a Dehn twist of the torus);
* non-examples: the trivial class on a compact space, so that nothing compact and simply
  connected fibres (the three-sphere, the closed three-ball, an arc); and a class that is not
  trivial, on the circle with a whisker;
* classifications: on the circle, on `S¹ × F` with `F` compact and simply connected (`S¹ × S²`
  and the solid torus `S¹ × D²`), and on the three-torus, a class fibres exactly when it is
  not trivial.
-/

namespace Circle

open Real Topology unitInterval Bundle

/-- The winding number is the isomorphism `π₁(S¹, z) ≃ ℤ` of the lemma library (which is built
from Mathlib's description of the fundamental group of a quotient by a group action). -/
theorem windingNumber_eq_fundamentalGroupEquiv (z : Circle) (γ : FundamentalGroup Circle z) :
    windingNumber z γ = fundamentalGroupEquiv z γ :=
  ofAdd_round_monodromy_exp z γ

/-- The defining property of the winding number: the lift of a loop class `γ` at `z` through
`Circle.exp`, started at `arg z`, ends at `arg z + n * 2π`, where `n` is the winding number. -/
theorem windingNumber_spec (z : Circle) (γ : FundamentalGroup Circle z) :
    (Circle.isCoveringMap_exp.monodromy γ (argLift z) : ℝ) =
      Complex.arg z + (Multiplicative.toAdd (windingNumber z γ) : ℤ) * (2 * π) := by
  rw [windingNumber_eq_fundamentalGroupEquiv]
  exact monodromy_exp_eq_fundamentalGroupEquiv z γ

/-- The winding number can be read off from an arbitrary lift `Γ` of a loop `γ` through
`Circle.exp`, whatever its starting point: it is `k` exactly when `Γ 1 = Γ 0 + k * 2π`. -/
theorem windingNumber_eq_iff {z : Circle} (γ : Path z z) (Γ : C(I, ℝ))
    (hΓ : ∀ t, Circle.exp (Γ t) = γ t) (k : ℤ) :
    windingNumber z (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) =
      Multiplicative.ofAdd k ↔ Γ 1 = Γ 0 + k * (2 * π) := by
  rw [windingNumber_eq_fundamentalGroupEquiv]
  exact fundamentalGroupEquiv_apply_eq_iff γ Γ hΓ k

/-- The loop `t ↦ exp (a + k * t * 2π)`, `0 ≤ t ≤ 1`, which starts at `exp a` and runs `k`
times counterclockwise around the circle, has winding number `k`. -/
theorem windingNumber_loop (a : ℝ) (k : ℤ) :
    ∃ γ : Path (Circle.exp a) (Circle.exp a),
      (∀ t : I, γ t = Circle.exp (a + k * t * (2 * π))) ∧
        windingNumber (Circle.exp a) (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) =
          Multiplicative.ofAdd k :=
  ⟨loop a k, fun _ => rfl, by
    rw [windingNumber_eq_fundamentalGroupEquiv, fundamentalGroupEquiv_loop]⟩

/-- Orientation convention: the loop `t ↦ exp (2πt)`, `0 ≤ t ≤ 1`, once around the circle
counterclockwise, has winding number `+1`. -/
theorem windingNumber_counterclockwise :
    ∃ γ : Path (Circle.exp 0) (Circle.exp 0), (∀ t : I, γ t = Circle.exp (2 * π * t)) ∧
      windingNumber (Circle.exp 0) (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) =
        Multiplicative.ofAdd 1 := by
  obtain ⟨γ, hγ, h⟩ := windingNumber_loop 0 1
  refine ⟨γ, fun t => (hγ t).trans (congrArg Circle.exp ?_), h⟩
  push_cast
  ring

/-- The clockwise loop `t ↦ exp (-2πt)`, `0 ≤ t ≤ 1`, has winding number `-1`. -/
theorem windingNumber_clockwise :
    ∃ γ : Path (Circle.exp 0) (Circle.exp 0), (∀ t : I, γ t = Circle.exp (-(2 * π * t))) ∧
      windingNumber (Circle.exp 0) (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) =
        Multiplicative.ofAdd (-1) := by
  obtain ⟨γ, hγ, h⟩ := windingNumber_loop 0 (-1)
  refine ⟨γ, fun t => (hγ t).trans (congrArg Circle.exp ?_), h⟩
  push_cast
  ring

/-- The winding number is an isomorphism: `π₁(S¹, z)` is infinite cyclic. -/
theorem windingNumber_bijective (z : Circle) : Function.Bijective (windingNumber z) := by
  have h : ⇑(windingNumber z) = ⇑(fundamentalGroupEquiv z) :=
    funext (windingNumber_eq_fundamentalGroupEquiv z)
  rw [h]
  exact (fundamentalGroupEquiv z).bijective

/-- The power map `z ↦ z ^ n` of the circle multiplies winding numbers by `n`. -/
theorem windingNumber_map_zpow (n : ℤ) (z : Circle) (γ : FundamentalGroup Circle z) :
    windingNumber (z ^ n)
        (FundamentalGroup.map (⟨fun w => w ^ n, continuous_zpow n⟩ : C(Circle, Circle)) z γ) =
      (windingNumber z γ) ^ n := by
  refine (windingNumber_eq_fundamentalGroupEquiv _ _).trans
    ((fundamentalGroupEquiv_map_zpow n z γ).trans ?_)
  rw [windingNumber_eq_fundamentalGroupEquiv]

/-- Complex conjugation `z ↦ z⁻¹` of the circle reverses loops: it changes the sign of the
winding number. -/
theorem windingNumber_map_inv (z : Circle) (γ : FundamentalGroup Circle z) :
    windingNumber z⁻¹
        (FundamentalGroup.map (⟨fun w => w⁻¹, continuous_inv⟩ : C(Circle, Circle)) z γ) =
      (windingNumber z γ)⁻¹ := by
  have h := fundamentalGroupEquiv_map_inv' (ContinuousMap.id Circle) z γ
  rw [FundamentalGroup.map_id_apply] at h
  rw [windingNumber_eq_fundamentalGroupEquiv, windingNumber_eq_fundamentalGroupEquiv]
  exact h

/-- The winding number does not depend on the base point: carrying a loop class along a path
does not change it. -/
theorem windingNumber_mulEquivOfPath {z w : Circle} (q : Path z w)
    (γ : FundamentalGroup Circle z) :
    windingNumber w (FundamentalGroup.fundamentalGroupMulEquivOfPath q γ) = windingNumber z γ := by
  rw [windingNumber_eq_fundamentalGroupEquiv, fundamentalGroupEquiv_mulEquivOfPath,
    windingNumber_eq_fundamentalGroupEquiv]

/-- The winding number is not trivial: the circle is not simply connected. -/
theorem windingNumber_ne_one : windingNumber (Circle.exp 0) ≠ 1 := by
  intro h
  obtain ⟨γ, -, h1⟩ := windingNumber_counterclockwise
  rw [h] at h1
  have h2 : (0 : ℤ) = 1 := congrArg Multiplicative.toAdd h1
  exact absurd h2 (by decide)

end Circle

namespace Topology

open Real Topology unitInterval Bundle Filter

universe u

variable {N : Type u} [TopologicalSpace N] {x₀ : N}

/-! ### Equivalent wordings and general properties -/

/-- A locally trivial map to the circle makes its own class fibre. -/
theorem fibersOverCircle_of_trivialization (f : C(N, Circle))
    (hf : ∀ b : Circle, ∃ e : Trivialization (f ⁻¹' {b}) f, b ∈ e.baseSet) :
    FibersOverCircle ((Circle.windingNumber (f x₀)).comp (FundamentalGroup.map f x₀)) :=
  ⟨f, hf, fun _ => rfl⟩

/-- The usual wording, with an abstract fibre `F`: `(N, φ)` fibers over the circle exactly when
some map `f : N → S¹` inducing `φ` is locally trivial with one fibre `F` over the whole circle.
(The definition uses the actual fibres `f⁻¹(b)`; they are all homeomorphic because the circle
is connected.) -/
theorem fibersOverCircle_iff_exists_fiber (φ : FundamentalGroup N x₀ →* Multiplicative ℤ) :
    FibersOverCircle φ ↔ ∃ (F : Type u) (_ : TopologicalSpace F) (f : C(N, Circle)),
      (∀ b : Circle, ∃ e : Trivialization F f, b ∈ e.baseSet) ∧
        ∀ γ : FundamentalGroup N x₀,
          Circle.windingNumber (f x₀) (FundamentalGroup.map f x₀ γ) = φ γ := by
  constructor
  · rintro ⟨f, hf, hφ⟩
    refine ⟨f ⁻¹' {1}, inferInstance, f, fun b => ?_, hφ⟩
    obtain ⟨e, he⟩ := hf b
    obtain ⟨g⟩ := Trivialization.nonempty_homeomorph_fiber hf b 1
    exact ⟨e.transFiberHomeomorph g, he⟩
  · rintro ⟨F, _, f, hf, hφ⟩
    refine ⟨f, fun b => ?_, hφ⟩
    obtain ⟨e, he⟩ := hf b
    obtain ⟨e', he'⟩ := e.exists_preimage_singleton he
    exact ⟨e', he' ▸ he⟩

/-- A map realising a fibred class can be taken to be a bundle projection in the usual sense:
it is surjective and open, and any two of its fibres are homeomorphic. -/
theorem FibersOverCircle.exists_surjective_isOpenMap
    {φ : FundamentalGroup N x₀ →* Multiplicative ℤ} (h : FibersOverCircle φ) :
    ∃ f : C(N, Circle), Function.Surjective f ∧ IsOpenMap f ∧
      (∀ b b' : Circle, Nonempty (f ⁻¹' {b} ≃ₜ f ⁻¹' {b'})) ∧
        ∀ γ : FundamentalGroup N x₀,
          Circle.windingNumber (f x₀) (FundamentalGroup.map f x₀ γ) = φ γ := by
  obtain ⟨f, hf, hφ⟩ := h
  refine ⟨f, fun b => ?_, ?_, Trivialization.nonempty_homeomorph_fiber hf, hφ⟩
  · obtain ⟨g⟩ := Trivialization.nonempty_homeomorph_fiber hf (f x₀) b
    exact ⟨(g ⟨x₀, rfl⟩ : N), (g ⟨x₀, rfl⟩).2⟩
  · refine IsOpenMap.of_nhds_le fun x => ?_
    obtain ⟨e, he⟩ := hf (f x)
    exact (e.map_proj_nhds (e.mem_source.2 he)).ge

/-- Homotopic maps to the circle have the same class, so the definition depends on the map
only through its homotopy class. -/
theorem windingNumber_map_eq_of_homotopic {f g : C(N, Circle)} (h : f.Homotopic g)
    (γ : FundamentalGroup N x₀) :
    Circle.windingNumber (f x₀) (FundamentalGroup.map f x₀ γ) =
      Circle.windingNumber (g x₀) (FundamentalGroup.map g x₀ γ) := by
  rw [Circle.windingNumber_eq_fundamentalGroupEquiv,
    Circle.fundamentalGroupEquiv_map_eq_of_homotopic h,
    ← Circle.windingNumber_eq_fundamentalGroupEquiv]

/-- The class of a pointwise product of two maps to the circle is the sum of their classes. -/
theorem windingNumber_map_mul (f g : C(N, Circle)) (γ : FundamentalGroup N x₀) :
    Circle.windingNumber ((f * g) x₀) (FundamentalGroup.map (f * g) x₀ γ) =
      Circle.windingNumber (f x₀) (FundamentalGroup.map f x₀ γ) *
        Circle.windingNumber (g x₀) (FundamentalGroup.map g x₀ γ) := by
  rw [Circle.windingNumber_eq_fundamentalGroupEquiv, Circle.fundamentalGroupEquiv_map_mul,
    ← Circle.windingNumber_eq_fundamentalGroupEquiv,
    ← Circle.windingNumber_eq_fundamentalGroupEquiv]

/-- The class of the pointwise inverse of a map to the circle, its complex conjugate, is the
negative of its class. -/
theorem windingNumber_map_continuousMap_inv (f : C(N, Circle)) (γ : FundamentalGroup N x₀) :
    Circle.windingNumber (f⁻¹ x₀) (FundamentalGroup.map f⁻¹ x₀ γ) =
      (Circle.windingNumber (f x₀) (FundamentalGroup.map f x₀ γ))⁻¹ := by
  rw [Circle.windingNumber_eq_fundamentalGroupEquiv, Circle.fundamentalGroupEquiv_map_inv',
    ← Circle.windingNumber_eq_fundamentalGroupEquiv]

/-- The class of the `n`-th power of a map to the circle is `n` times its class. -/
theorem windingNumber_map_continuousMap_zpow (n : ℤ) (f : C(N, Circle))
    (γ : FundamentalGroup N x₀) :
    Circle.windingNumber ((f ^ n) x₀) (FundamentalGroup.map (f ^ n) x₀ γ) =
      Circle.windingNumber (f x₀) (FundamentalGroup.map f x₀ γ) ^ n := by
  have h : f ^ n = (⟨fun w => w ^ n, continuous_zpow n⟩ : C(Circle, Circle)).comp f :=
    ContinuousMap.ext fun _ => rfl
  rw [h, FundamentalGroup.map_comp_apply]
  exact Circle.windingNumber_map_zpow n _ _

/-- The second wording of the source: on a path-connected, locally path-connected space,
`(N, φ)` fibers over the circle exactly when the homotopy class of maps `N → S¹` determined by
`φ` contains a bundle projection.  Here the class `φ` is given by a representative `g`. -/
theorem fibersOverCircle_iff_exists_homotopic [PathConnectedSpace N] [LocallyPathConnectedSpace N]
    (g : C(N, Circle)) :
    FibersOverCircle ((Circle.windingNumber (g x₀)).comp (FundamentalGroup.map g x₀)) ↔
      ∃ f : C(N, Circle), f.Homotopic g ∧
        ∀ b : Circle, ∃ e : Trivialization (f ⁻¹' {b}) f, b ∈ e.baseSet := by
  constructor
  · rintro ⟨f, hf, hφ⟩
    refine ⟨f, Circle.homotopic_of_fundamentalGroupEquiv_map_eq f g x₀ fun γ => ?_, hf⟩
    rw [← Circle.windingNumber_eq_fundamentalGroupEquiv,
      ← Circle.windingNumber_eq_fundamentalGroupEquiv]
    exact hφ γ
  · rintro ⟨f, hfg, hf⟩
    exact ⟨f, hf, fun γ => windingNumber_map_eq_of_homotopic hfg γ⟩

/-- Fibring does not depend on the base point: a class fibres exactly when the class that
corresponds to it at another base point, along any path, does. -/
theorem fibersOverCircle_comp_mulEquivOfPath_iff {x₁ : N} (p : Path x₁ x₀)
    (φ : FundamentalGroup N x₀ →* Multiplicative ℤ) :
    FibersOverCircle (φ.comp (FundamentalGroup.fundamentalGroupMulEquivOfPath p).toMonoidHom) ↔
      FibersOverCircle φ := by
  have key : ∀ (f : C(N, Circle)) (γ : FundamentalGroup N x₁),
      Circle.windingNumber (f x₀) (FundamentalGroup.map f x₀
        (FundamentalGroup.fundamentalGroupMulEquivOfPath p γ)) =
      Circle.windingNumber (f x₁) (FundamentalGroup.map f x₁ γ) := fun f γ => by
    rw [FundamentalGroup.map_fundamentalGroupMulEquivOfPath]
    exact Circle.windingNumber_mulEquivOfPath _ _
  constructor
  · rintro ⟨f, hf, hφ⟩
    refine ⟨f, hf, fun δ => ?_⟩
    have h := hφ ((FundamentalGroup.fundamentalGroupMulEquivOfPath p).symm δ)
    rw [← key] at h
    simpa using h
  · rintro ⟨f, hf, hφ⟩
    refine ⟨f, hf, fun γ => ?_⟩
    rw [← key]
    exact hφ _

/-- Fibring is invariant under homeomorphisms: a fibred class pulls back to a fibred class. -/
theorem FibersOverCircle.comp_homeomorph {N' : Type*} [TopologicalSpace N'] (h : N' ≃ₜ N)
    {x₀' : N'} {φ : FundamentalGroup N ((h : C(N', N)) x₀') →* Multiplicative ℤ}
    (hφ : FibersOverCircle φ) :
    FibersOverCircle (φ.comp (FundamentalGroup.map (h : C(N', N)) x₀')) := by
  obtain ⟨f, hf, hcl⟩ := hφ
  refine ⟨f.comp (h : C(N', N)), fun b => ?_, fun γ => ?_⟩
  · obtain ⟨e, he⟩ := hf b
    obtain ⟨e', he'⟩ := (e.compHomeomorph h).exists_preimage_singleton (b := b) he
    exact ⟨e', he' ▸ he⟩
  · rw [FundamentalGroup.map_comp_apply]
    exact hcl _

/-- A class fibres if and only if its negative does: compose the bundle projection with the
complex conjugation of the circle. -/
theorem FibersOverCircle.inv {φ : FundamentalGroup N x₀ →* Multiplicative ℤ}
    (h : FibersOverCircle φ) : FibersOverCircle φ⁻¹ := by
  obtain ⟨f, hf, hφ⟩ := h
  refine ⟨f⁻¹, fun b => ?_, fun γ => ?_⟩
  · obtain ⟨e, he⟩ := hf b⁻¹
    have hb : b ∈ (e.homeomorphComp (Homeomorph.inv Circle)).baseSet := he
    obtain ⟨e', he'⟩ := (e.homeomorphComp (Homeomorph.inv Circle)).exists_preimage_singleton hb
    exact ⟨e', he' ▸ hb⟩
  · rw [windingNumber_map_continuousMap_inv, hφ γ]
    rfl

/-- A class fibres if and only if its negative does. -/
theorem fibersOverCircle_inv_iff (φ : FundamentalGroup N x₀ →* Multiplicative ℤ) :
    FibersOverCircle φ⁻¹ ↔ FibersOverCircle φ :=
  ⟨fun h => inv_inv φ ▸ h.inv, fun h => h.inv⟩

/-! ### The trivial class -/

/-- The trivial class does not fibre on a compact, path-connected and locally path-connected
space (such as a compact connected manifold): a map to the circle that is trivial on the
fundamental group lifts to a real function, which has a maximum, and a bundle projection is
open. -/
theorem not_fibersOverCircle_one [CompactSpace N] [PathConnectedSpace N]
    [LocallyPathConnectedSpace N] :
    ¬ FibersOverCircle (1 : FundamentalGroup N x₀ →* Multiplicative ℤ) := by
  rintro ⟨f, hf, hφ⟩
  have h1 : ∀ γ : FundamentalGroup N x₀, FundamentalGroup.map f x₀ γ = 1 := fun γ => by
    apply (Circle.windingNumber_bijective (f x₀)).1
    rw [hφ γ, map_one]
    rfl
  have : Nonempty N := ⟨x₀⟩
  obtain ⟨x₁, hx₁⟩ := Circle.exists_map_nhds_ne_of_map_eq_one f x₀ h1
  obtain ⟨e, he⟩ := hf (f x₁)
  exact hx₁ (e.map_proj_nhds (e.mem_source.2 he))

/-- On a compact, path-connected and locally path-connected space, a class that fibres is not
trivial. -/
theorem FibersOverCircle.ne_one [CompactSpace N] [PathConnectedSpace N]
    [LocallyPathConnectedSpace N] {φ : FundamentalGroup N x₀ →* Multiplicative ℤ}
    (h : FibersOverCircle φ) : φ ≠ 1 := fun h1 => not_fibersOverCircle_one (h1 ▸ h)

/-- Compactness cannot be dropped there: the real line fibres over the circle through the
universal covering `Circle.exp`, with its only class, the trivial one. -/
theorem fibersOverCircle_real (x₀ : ℝ) (φ : FundamentalGroup ℝ x₀ →* Multiplicative ℤ) :
    FibersOverCircle φ := by
  refine ⟨⟨Circle.exp, Circle.exp.continuous⟩, fun b => ?_, fun γ => ?_⟩
  · have hne : Nonempty (Circle.exp ⁻¹' {b}) := ⟨⟨Complex.arg b, Circle.exp_arg b⟩⟩
    exact ⟨(Circle.isCoveringMap_exp b).toTrivialization,
      (Circle.isCoveringMap_exp b).mem_toTrivialization_baseSet⟩
  · rw [Subsingleton.elim γ 1, map_one, map_one, map_one]

/-- Nothing compact, simply connected and locally path-connected fibres over the circle. -/
theorem not_fibersOverCircle_of_simplyConnected [CompactSpace N] [SimplyConnectedSpace N]
    [LocallyPathConnectedSpace N] (φ : FundamentalGroup N x₀ →* Multiplicative ℤ) :
    ¬ FibersOverCircle φ := by
  have h : φ = 1 := by
    ext γ
    rw [Subsingleton.elim γ 1, map_one]
    rfl
  rw [h]
  exact not_fibersOverCircle_one

/-- The three-sphere, the unit sphere of `ℝ⁴`, does not fibre over the circle, for any
class. -/
theorem not_fibersOverCircle_sphere (v : EuclideanSpace ℝ (Fin 4))
    (hv : v ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (φ : FundamentalGroup (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ⟨v, hv⟩ →*
      Multiplicative ℤ) : ¬ FibersOverCircle φ := by
  have h1 : SimplyConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
  have h2 : LocallyPathConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) _
  exact not_fibersOverCircle_of_simplyConnected φ

/-- The closed three-ball, the closed unit ball of `ℝ³`, does not fibre over the circle. -/
theorem not_fibersOverCircle_closedBall (v : EuclideanSpace ℝ (Fin 3))
    (hv : v ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1)
    (φ : FundamentalGroup (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) ⟨v, hv⟩ →*
      Multiplicative ℤ) : ¬ FibersOverCircle φ := by
  have h0 : ContractibleSpace (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    (convex_closedBall _ _).contractibleSpace ⟨0, by simp⟩
  have h2 : LocallyPathConnectedSpace (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    (convex_closedBall _ _).locallyPathConnectedSpace
  exact not_fibersOverCircle_of_simplyConnected φ

/-- An arc, the interval from `0` to `1`, does not fibre over the circle (although it maps
homeomorphically onto an arc of the circle, which is a bundle over the interior of that
arc). -/
theorem not_fibersOverCircle_unitInterval (x₀ : unitInterval)
    (φ : FundamentalGroup unitInterval x₀ →* Multiplicative ℤ) : ¬ FibersOverCircle φ := by
  have h0 : ContractibleSpace unitInterval :=
    (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, unitInterval.zero_mem⟩
  have h1 : LocallyPathConnectedSpace unitInterval :=
    (convex_Icc (0 : ℝ) 1).locallyPathConnectedSpace
  exact not_fibersOverCircle_of_simplyConnected φ

/-! ### A class that is not trivial and does not fibre -/

/-- The circle with a whisker, the unit circle of the complex plane with the segment from `1`
to `2` attached, does not fibre over the circle, for any class.  Near the tip `2` of the whisker
the space is a half-open interval with the tip as its end point, while a bundle over the circle
contains an arc through each of its points: a local section `s ↦ x(s)` of the projection.  The
real part of `x(s)` would be an injective continuous function with an interior maximum at the
tip. -/
theorem not_fibersOverCircle_circleWhisker
    {x₀ : {w : ℂ | ‖w‖ = 1 ∨ w.im = 0 ∧ 1 ≤ w.re ∧ w.re ≤ 2}}
    (φ : FundamentalGroup {w : ℂ | ‖w‖ = 1 ∨ w.im = 0 ∧ 1 ≤ w.re ∧ w.re ≤ 2} x₀ →*
      Multiplicative ℤ) : ¬ FibersOverCircle φ := by
  have key : ∀ f : C(CircleWhisker.carrier, Circle),
      ¬ ∀ b : Circle, ∃ e : Trivialization (f ⁻¹' {b}) f, b ∈ e.baseSet := by
    intro f hf
    obtain ⟨e, he⟩ := hf (f CircleWhisker.tip)
    have htip : CircleWhisker.tip ∈ e.source := e.mem_source.2 he
    obtain ⟨y, hy⟩ : ∃ y, y = (e CircleWhisker.tip).2 := ⟨_, rfl⟩
    -- the local section of `f` through the tip, along the arc `s ↦ f tip * exp s`
    obtain ⟨sec, hsec⟩ : ∃ sec : ℝ → CircleWhisker.carrier, sec = fun s =>
      e.toOpenPartialHomeomorph.symm (f CircleWhisker.tip * Circle.exp s, y) := ⟨_, rfl⟩
    have hS : IsOpen {s : ℝ | f CircleWhisker.tip * Circle.exp s ∈ e.baseSet} :=
      e.open_baseSet.preimage (continuous_const.mul Circle.exp.continuous)
    have h0S : (0 : ℝ) ∈ {s : ℝ | f CircleWhisker.tip * Circle.exp s ∈ e.baseSet} := by
      show f CircleWhisker.tip * Circle.exp 0 ∈ e.baseSet
      rw [Circle.exp_zero, mul_one]
      exact he
    have hsecc : ContinuousOn sec {s : ℝ | f CircleWhisker.tip * Circle.exp s ∈ e.baseSet} := by
      rw [hsec]
      exact (e.continuousOn_symm_prodMk_left (v := y)).comp
        (continuous_const.mul Circle.exp.continuous).continuousOn (fun s hs => hs)
    have hsec0 : sec 0 = CircleWhisker.tip := by
      rw [hsec]
      show e.toOpenPartialHomeomorph.symm (f CircleWhisker.tip * Circle.exp 0, y) = _
      rw [Circle.exp_zero, mul_one, hy]
      exact e.symm_apply_mk_proj htip
    have hfsec : ∀ s ∈ {s : ℝ | f CircleWhisker.tip * Circle.exp s ∈ e.baseSet},
        f (sec s) = f CircleWhisker.tip * Circle.exp s := fun s hs => by
      rw [hsec]
      exact e.proj_symm_apply' hs
    -- its real part is continuous, larger than `1` near `0`, and equal to `2` at `0`
    have hθc : ContinuousOn (fun s => ((sec s : CircleWhisker.carrier) : ℂ).re)
        {s : ℝ | f CircleWhisker.tip * Circle.exp s ∈ e.baseSet} :=
      Complex.continuous_re.comp_continuousOn (continuous_subtype_val.comp_continuousOn hsecc)
    have hT : IsOpen ({s : ℝ | f CircleWhisker.tip * Circle.exp s ∈ e.baseSet} ∩
        (fun s => ((sec s : CircleWhisker.carrier) : ℂ).re) ⁻¹' Set.Ioi 1) :=
      hθc.isOpen_inter_preimage hS isOpen_Ioi
    have hθ0 : ((sec 0 : CircleWhisker.carrier) : ℂ).re = 2 := by
      rw [hsec0, CircleWhisker.coe_tip]
      norm_num
    have h0T : (0 : ℝ) ∈ {s : ℝ | f CircleWhisker.tip * Circle.exp s ∈ e.baseSet} ∩
        (fun s => ((sec s : CircleWhisker.carrier) : ℂ).re) ⁻¹' Set.Ioi 1 := by
      refine ⟨h0S, ?_⟩
      show 1 < ((sec 0 : CircleWhisker.carrier) : ℂ).re
      rw [hθ0]
      norm_num
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hT 0 h0T
    obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = min ε 1 / 2 := ⟨_, rfl⟩
    have hδpos : 0 < δ := by
      rw [hδ]
      positivity
    have hδε : δ < ε := by
      have := min_le_left ε 1
      rw [hδ]
      linarith
    have hδ1 : δ ≤ 1 / 2 := by
      have := min_le_right ε 1
      rw [hδ]
      linarith
    have hsub : Set.Icc (-δ) δ ⊆ {s : ℝ | f CircleWhisker.tip * Circle.exp s ∈ e.baseSet} ∩
        (fun s => ((sec s : CircleWhisker.carrier) : ℂ).re) ⁻¹' Set.Ioi 1 := fun s hs => by
      refine hball ?_
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
      constructor <;> linarith [hs.1, hs.2]
    -- it is injective near `0`, because points of the whisker are determined by their real part
    have hpi : (2 : ℝ) ≤ π := Real.two_le_pi
    have hinj : Set.InjOn (fun s => ((sec s : CircleWhisker.carrier) : ℂ).re)
        (Set.Icc (-δ) δ) := by
      intro s hs t ht hst
      have h1 : sec s = sec t := CircleWhisker.eq_of_re_eq (hsub hs).2 hst
      have h2 : f CircleWhisker.tip * Circle.exp s = f CircleWhisker.tip * Circle.exp t := by
        rw [← hfsec s (hsub hs).1, ← hfsec t (hsub ht).1, h1]
      have h3 : Circle.exp s = Circle.exp t := mul_left_cancel h2
      have h4 : Complex.arg (Circle.exp s) = Complex.arg (Circle.exp t) := by rw [h3]
      rwa [Circle.arg_exp (by linarith [hs.1]) (by linarith [hs.2]),
        Circle.arg_exp (by linarith [ht.1]) (by linarith [ht.2])] at h4
    -- so it is strictly monotone there, and exceeds `2` on one side of `0`
    have h0mem : (0 : ℝ) ∈ Set.Icc (-δ) δ := ⟨by linarith, hδpos.le⟩
    rcases ContinuousOn.strictMonoOn_of_injOn_Icc' (by linarith : -δ ≤ δ)
      (hθc.mono fun s hs => (hsub hs).1) hinj with hmono | hanti
    · have h := hmono h0mem (Set.right_mem_Icc.2 (by linarith)) hδpos
      have h2 := CircleWhisker.re_le_two (sec δ)
      linarith
    · have h := hanti (Set.left_mem_Icc.2 (by linarith)) h0mem (by linarith)
      have h2 := CircleWhisker.re_le_two (sec (-δ))
      linarith
  rintro ⟨f, hf, -⟩
  exact key f hf

/-- A class that is not trivial need not fibre: the circle with a whisker carries a class that
is not trivial, the class of its radial retraction `w ↦ w / ‖w‖` onto the circle, and by the
previous test no class on it fibres. -/
theorem exists_ne_one_and_not_fibersOverCircle :
    ∃ (x₀ : {w : ℂ | ‖w‖ = 1 ∨ w.im = 0 ∧ 1 ≤ w.re ∧ w.re ≤ 2})
      (φ : FundamentalGroup {w : ℂ | ‖w‖ = 1 ∨ w.im = 0 ∧ 1 ≤ w.re ∧ w.re ≤ 2} x₀ →*
        Multiplicative ℤ), φ ≠ 1 ∧ ¬ FibersOverCircle φ := by
  refine ⟨CircleWhisker.circleMap 1,
    (Circle.windingNumber (CircleWhisker.retraction (CircleWhisker.circleMap 1))).comp
      (FundamentalGroup.map CircleWhisker.retraction (CircleWhisker.circleMap 1)),
    fun h => ?_, not_fibersOverCircle_circleWhisker _⟩
  obtain ⟨γ, hγ⟩ := (Circle.windingNumber_bijective 1).2 (Multiplicative.ofAdd 1)
  have key : ∀ k : C(Circle, Circle), k = ContinuousMap.id Circle →
      Circle.windingNumber (k 1) (FundamentalGroup.map k 1 γ) = Circle.windingNumber 1 γ := by
    rintro k rfl
    rw [FundamentalGroup.map_id_apply]
    rfl
  have h1 : Circle.windingNumber (CircleWhisker.retraction (CircleWhisker.circleMap 1))
      (FundamentalGroup.map CircleWhisker.retraction (CircleWhisker.circleMap 1)
        (FundamentalGroup.map CircleWhisker.circleMap 1 γ)) = Circle.windingNumber 1 γ := by
    rw [← FundamentalGroup.map_comp_apply]
    exact key _ (ContinuousMap.ext CircleWhisker.retraction_circleMap)
  have h2 : Circle.windingNumber (CircleWhisker.retraction (CircleWhisker.circleMap 1))
      (FundamentalGroup.map CircleWhisker.retraction (CircleWhisker.circleMap 1)
        (FundamentalGroup.map CircleWhisker.circleMap 1 γ)) = 1 :=
    DFunLike.congr_fun h _
  rw [h1, hγ] at h2
  exact absurd (congrArg Multiplicative.toAdd h2) (by decide)

/-! ### Examples and classifications -/

/-- The product bundle: for every space `F`, the projection `S¹ × F → S¹` makes its class
fibre. -/
theorem fibersOverCircle_fst (F : Type*) [TopologicalSpace F] (x₀ : Circle × F) :
    FibersOverCircle
      ((Circle.windingNumber x₀.1).comp (FundamentalGroup.map ContinuousMap.fst x₀)) :=
  fibersOverCircle_of_trivialization ContinuousMap.fst fun b => Trivialization.exists_fst b

/-- A nonzero multiple of the class of the projection `S¹ × F → S¹` fibres as well: compose
the projection with the power map `z ↦ z ^ n` of the circle, a covering. -/
theorem fibersOverCircle_fst_zpow (F : Type*) [TopologicalSpace F] (x₀ : Circle × F) {n : ℤ}
    (hn : n ≠ 0) :
    FibersOverCircle
      (((Circle.windingNumber x₀.1).comp (FundamentalGroup.map ContinuousMap.fst x₀)) ^ n) := by
  refine ⟨(Circle.zpowMap n).comp ContinuousMap.fst, fun b => ?_, fun γ => ?_⟩
  · obtain ⟨e, he⟩ := Circle.exists_trivialization_zpow hn b
    obtain ⟨e', he'⟩ := e.exists_comp_fst (X := F)
    have hb : b ∈ e'.baseSet := he' ▸ he
    obtain ⟨e'', he''⟩ := e'.exists_preimage_singleton hb
    exact ⟨e'', he'' ▸ hb⟩
  · rw [FundamentalGroup.map_comp_apply]
    exact Circle.windingNumber_map_zpow n _ _

/-- On the circle itself, the `n`-th multiple of the generator of `H¹(S¹; ℤ) = ℤ` fibres
exactly when `n ≠ 0`: it is realised by the covering `z ↦ z ^ n`, while the zero class is only
realised by null-homotopic maps. -/
theorem fibersOverCircle_windingNumber_zpow_iff (z : Circle) (n : ℤ) :
    FibersOverCircle (Circle.windingNumber z ^ n) ↔ n ≠ 0 := by
  have hlpc : LocallyPathConnectedSpace Circle := Circle.locallyPathConnectedSpace
  constructor
  · rintro h rfl
    rw [zpow_zero] at h
    exact not_fibersOverCircle_one h
  · intro hn
    exact ⟨Circle.zpowMap n, fun b => Circle.exists_trivialization_zpow hn b,
      fun γ => Circle.windingNumber_map_zpow n z γ⟩

/-- On `S¹ × F` with `F` simply connected, the projection onto the circle induces an
isomorphism `π₁(S¹ × F) ≅ ℤ`. -/
theorem windingNumber_comp_map_fst_bijective (F : Type*) [TopologicalSpace F]
    [SimplyConnectedSpace F] (z : Circle) (y : F) :
    Function.Bijective
      ((Circle.windingNumber z).comp (FundamentalGroup.map ContinuousMap.fst (z, y))) :=
  (Circle.windingNumber_bijective z).comp (FundamentalGroup.fstMulEquiv z y).bijective

/-- On `S¹ × F` with `F` compact, simply connected and locally path-connected, a class fibres
over the circle exactly when it is not trivial. -/
theorem fibersOverCircle_circle_prod_iff (F : Type*) [TopologicalSpace F] [CompactSpace F]
    [SimplyConnectedSpace F] [LocallyPathConnectedSpace F] (z : Circle) (y : F)
    (φ : FundamentalGroup (Circle × F) (z, y) →* Multiplicative ℤ) :
    FibersOverCircle φ ↔ φ ≠ 1 := by
  have hlpc : LocallyPathConnectedSpace Circle := Circle.locallyPathConnectedSpace
  refine ⟨fun h => h.ne_one, fun h => ?_⟩
  obtain ⟨n, rfl⟩ := MonoidHom.exists_eq_zpow_of_bijective _
    (windingNumber_comp_map_fst_bijective F z y) φ
  refine fibersOverCircle_fst_zpow F (z, y) ?_
  rintro rfl
  exact h (zpow_zero _)

/-- `S¹ × S²`, with `S²` the unit sphere of `ℝ³`: a class fibres over the circle exactly when
it is not trivial. -/
theorem fibersOverCircle_circle_prod_sphere_iff (z : Circle) (v : EuclideanSpace ℝ (Fin 3))
    (hv : v ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    (φ : FundamentalGroup (Circle × Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
      (z, ⟨v, hv⟩) →* Multiplicative ℤ) : FibersOverCircle φ ↔ φ ≠ 1 := by
  have h1 : SimplyConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    EuclideanSpace.simplyConnectedSpace_sphere (n := 2) le_rfl
  have h2 : LocallyPathConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 2)) _
  exact fibersOverCircle_circle_prod_iff
    (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) z ⟨v, hv⟩ φ

/-- The solid torus `S¹ × D²`, with `D²` the closed unit disc of `ℝ²`: a class fibres over the
circle exactly when it is not trivial. -/
theorem fibersOverCircle_solidTorus_iff (z : Circle) (v : EuclideanSpace ℝ (Fin 2))
    (hv : v ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)
    (φ : FundamentalGroup (Circle × Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)
      (z, ⟨v, hv⟩) →* Multiplicative ℤ) : FibersOverCircle φ ↔ φ ≠ 1 := by
  have h0 : ContractibleSpace (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    (convex_closedBall _ _).contractibleSpace ⟨0, by simp⟩
  have h2 : LocallyPathConnectedSpace (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    (convex_closedBall _ _).locallyPathConnectedSpace
  exact fibersOverCircle_circle_prod_iff
    (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) z ⟨v, hv⟩ φ

/-- On the three-torus `S¹ × S¹ × S¹`, a class fibres over the circle exactly when it is not
trivial: the class with coordinates `(a, b, c)` is induced by the character
`(z₁, z₂, z₃) ↦ z₁ ^ a * z₂ ^ b * z₃ ^ c`, a bundle projection unless `a = b = c = 0`. -/
theorem fibersOverCircle_torus_iff (x₀ : Circle × Circle × Circle)
    (φ : FundamentalGroup (Circle × Circle × Circle) x₀ →* Multiplicative ℤ) :
    FibersOverCircle φ ↔ φ ≠ 1 := by
  have hlpc : LocallyPathConnectedSpace Circle := Circle.locallyPathConnectedSpace
  refine ⟨fun h => h.ne_one, fun hφ => ?_⟩
  obtain ⟨z₁, z₂, z₃⟩ := x₀
  obtain ⟨φ₁, φ', h1⟩ := FundamentalGroup.exists_eq_mul_of_prod z₁ (z₂, z₃) φ
  obtain ⟨φ₂, φ₃, h2⟩ := FundamentalGroup.exists_eq_mul_of_prod z₂ z₃ φ'
  obtain ⟨a, rfl⟩ := MonoidHom.exists_eq_zpow_of_bijective _ (Circle.windingNumber_bijective z₁) φ₁
  obtain ⟨b, rfl⟩ := MonoidHom.exists_eq_zpow_of_bijective _ (Circle.windingNumber_bijective z₂) φ₂
  obtain ⟨c, rfl⟩ := MonoidHom.exists_eq_zpow_of_bijective _ (Circle.windingNumber_bijective z₃) φ₃
  have key : ∀ γ : FundamentalGroup (Circle × Circle × Circle) (z₁, z₂, z₃), φ γ =
      (Circle.windingNumber z₁ ^ a) (FundamentalGroup.map ContinuousMap.fst (z₁, z₂, z₃) γ) *
        ((Circle.windingNumber z₂ ^ b) (FundamentalGroup.map ContinuousMap.fst (z₂, z₃)
            (FundamentalGroup.map ContinuousMap.snd (z₁, z₂, z₃) γ)) *
          (Circle.windingNumber z₃ ^ c) (FundamentalGroup.map ContinuousMap.snd (z₂, z₃)
            (FundamentalGroup.map ContinuousMap.snd (z₁, z₂, z₃) γ))) :=
    fun γ => (h1 γ).trans (congrArg (HMul.hMul _) (h2 _))
  have habc : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0 := by
    by_contra hcon
    have ha : a = 0 := by_contra fun h => hcon (Or.inl h)
    have hb : b = 0 := by_contra fun h => hcon (Or.inr (Or.inl h))
    have hc : c = 0 := by_contra fun h => hcon (Or.inr (Or.inr h))
    subst ha hb hc
    refine hφ (MonoidHom.ext fun γ => (key γ).trans ?_)
    rw [zpow_zero, zpow_zero, zpow_zero]
    rfl
  refine ⟨((Circle.zpowMap a).comp ContinuousMap.fst) *
    (((Circle.zpowMap b).comp (ContinuousMap.fst.comp ContinuousMap.snd)) *
      ((Circle.zpowMap c).comp (ContinuousMap.snd.comp ContinuousMap.snd))),
    fun u => Circle.exists_trivialization_torusCharacter habc u, fun γ => ?_⟩
  have hpow : ∀ (n : ℤ) (f : C(Circle × Circle × Circle, Circle)),
      Circle.windingNumber (((Circle.zpowMap n).comp f) (z₁, z₂, z₃))
          (FundamentalGroup.map ((Circle.zpowMap n).comp f) (z₁, z₂, z₃) γ) =
        Circle.windingNumber (f (z₁, z₂, z₃)) (FundamentalGroup.map f (z₁, z₂, z₃) γ) ^ n :=
    fun n f => windingNumber_map_continuousMap_zpow n f γ
  rw [windingNumber_map_mul, windingNumber_map_mul, hpow, hpow, hpow, key γ,
    FundamentalGroup.map_comp_apply, FundamentalGroup.map_comp_apply]
  rfl

/-- Every mapping torus fibres over the circle.  Let `ψ` be a homeomorphism of a space `X` and
let `M` be its mapping torus: the quotient of `X × ℝ`, by a quotient map `q`, that identifies
`(x, t)` with `(ψ ^ n x, t + n)` for every integer `n`.  The map `p : M → S¹` induced by
`(x, t) ↦ exp (2πt)`, whose fibres are copies of `X`, makes its class fibre. -/
theorem fibersOverCircle_of_isQuotientMap {X M : Type*} [TopologicalSpace X]
    [TopologicalSpace M] (ψ : X ≃ₜ X) (q : X × ℝ → M) (hq : IsQuotientMap q)
    (hqq : ∀ a b : X × ℝ, q a = q b ↔ ∃ n : ℤ, b = ((ψ ^ n) a.1, a.2 + n))
    (p : C(M, Circle)) (hp : ∀ a : X × ℝ, p (q a) = Circle.exp (2 * π * a.2)) (m : M) :
    FibersOverCircle ((Circle.windingNumber (p m)).comp (FundamentalGroup.map p m)) := by
  have h : MappingTorusB.IsPresentation ψ q := ⟨hq, hqq⟩
  refine fibersOverCircle_of_trivialization _ fun b => ?_
  obtain ⟨e, he⟩ := h.exists_trivialization hp b
  obtain ⟨e', he'⟩ := e.exists_preimage_singleton he
  exact ⟨e', he' ▸ he⟩

/-- The same for the mapping torus `MappingTorusB ψ` of the library, with its projection
`MappingTorusB.proj ψ` to the circle. -/
theorem fibersOverCircle_mappingTorus {X : Type*} [TopologicalSpace X] (ψ : X ≃ₜ X)
    (m : MappingTorusB ψ) :
    FibersOverCircle ((Circle.windingNumber (MappingTorusB.proj ψ m)).comp
      (FundamentalGroup.map (MappingTorusB.proj ψ) m)) :=
  fibersOverCircle_of_isQuotientMap ψ (MappingTorusB.mk ψ) (MappingTorusB.isQuotientMap_mk ψ)
    (fun _ _ => MappingTorusB.mk_eq_mk_iff ψ) (MappingTorusB.proj ψ)
    (fun a => MappingTorusB.proj_mk ψ a.1 a.2) m

/-- A three-manifold that is not a product: the mapping torus of the Dehn twist
`(z, w) ↦ (z, w * z)` of the torus `S¹ × S¹` fibres over the circle, with torus fibres. -/
theorem fibersOverCircle_mappingTorus_dehnTwist
    (m : MappingTorusB (Homeomorph.shearMulRight Circle)) :
    FibersOverCircle
      ((Circle.windingNumber (MappingTorusB.proj (Homeomorph.shearMulRight Circle) m)).comp
        (FundamentalGroup.map (MappingTorusB.proj (Homeomorph.shearMulRight Circle)) m)) :=
  fibersOverCircle_mappingTorus _ m

end Topology
