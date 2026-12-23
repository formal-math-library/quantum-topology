/-
Tests for mod 2 classes and isomorphisms up to a group of them.
-/
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import Mathlib.Analysis.InnerProductSpace.PiL2
import Canon.TopologicalTheories.Excision.SignClass
import Canon.Lemmas.TopologicalTheories.Excision.CircleClasses
import Canon.Lemmas.TopologicalTheories.Excision.CircleModel
import Canon.Lemmas.TopologicalTheories.Excision.TorusFrames
import Canon.Lemmas.GaugeAnalysis.TwistedTorusDual

/-!
# Tests for mod 2 classes

The trivial subgroup gives back the isomorphisms of determinant one, a hypersurface that is empty
gives no classes and one that is everything gives all of them.  On the circle the winding number
modulo two is a non-zero class, dual to a point; it is the obstruction of the rotation of the
frames by the angle, which is an isomorphism for the group dual to the point and none for the
trivial group.  On the three-torus the turn by the first angle is one for the dual of the torus
across the first direction and none for the dual of the torus across the second.  For the bundle
on the three-torus that is twisted along a circle, the dual of a torus that meets the circle once
makes one point of two flat connections.
-/

noncomputable section

namespace FarTopology.Excision.SignClassSanity

open scoped Manifold ContDiff Quaternion Topology
open Set
open InstantonWeb InstantonWeb.FlatModel

/-! ### Loops -/

/-- A class is additive on composite loops. -/
theorem apply_trans {Y : Type*} [TopologicalSpace Y] (s : signClasses Y) {x : Y}
    (γ δ : Path x x) : s.1 x (γ.trans δ) = s.1 x γ + s.1 x δ :=
  s.2.2.1 x γ δ

/-- A class vanishes on constant loops, and on the reverse of a loop it has the same value. -/
theorem apply_refl_symm {Y : Type*} [TopologicalSpace Y] (s : signClasses Y) {x : Y}
    (γ : Path x x) : s.1 x (Path.refl x) = 0 ∧ s.1 x γ.symm = s.1 x γ := by
  have h0 : s.1 x (Path.refl x) = 0 := by
    have h := s.2.2.1 x (Path.refl x) (Path.refl x)
    rw [Path.refl_trans_refl] at h
    simpa using h
  refine ⟨h0, ?_⟩
  have h := s.2.2.1 x γ γ.symm
  rw [s.2.1 x _ _ (Nonempty.intro (Path.Homotopy.reflTransSymm γ).symm), h0] at h
  rw [← ZModModule.neg_eq_self (s.1 x γ)]
  exact (neg_eq_of_add_eq_zero_right h.symm).symm

/-- A simply connected space has no class but zero. -/
theorem eq_zero_of_simplyConnected {Y : Type*} [TopologicalSpace Y] [SimplyConnectedSpace Y]
    (s : signClasses Y) : s = 0 := by
  refine Subtype.ext (funext fun x => funext fun γ => ?_)
  exact (s.2.1 x γ (Path.refl x) (SimplyConnectedSpace.paths_homotopic γ _)).trans
    (apply_refl_symm s γ).1

/-- On a path connected space the classes are the homomorphisms of the fundamental group to
`ℤ/2`: each extends to exactly one class. -/
theorem existsUnique_signClasses_fundamentalGroup {Y : Type*} [TopologicalSpace Y]
    [PathConnectedSpace Y] (x : Y) (f : FundamentalGroup Y x →* Multiplicative (ZMod 2)) :
    ∃! s : signClasses Y, ∀ γ : Path x x,
      s.1 x γ =
        Multiplicative.toAdd (f (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ))) := by
  let F : Path.Homotopic.Quotient x x → ZMod 2 := fun a =>
    Multiplicative.toAdd (f (FundamentalGroup.fromPath a))
  have hF : ∀ a b : Path.Homotopic.Quotient x x, F (a.trans b) = F a + F b := fun a b => by
    have h : f (FundamentalGroup.fromPath (a.trans b)) =
        f (FundamentalGroup.fromPath b) * f (FundamentalGroup.fromPath a) :=
      f.map_mul (FundamentalGroup.fromPath b) (FundamentalGroup.fromPath a)
    simp only [F, h, toAdd_mul]
    exact add_comm _ _
  have hconj : ∀ a b : Path.Homotopic.Quotient x x, F (a.trans (b.trans a.symm)) = F b := by
    intro a b
    have h : F a + F a.symm = F (Path.Homotopic.Quotient.refl x) := by
      rw [← hF, Path.Homotopic.Quotient.trans_symm]
    have h1 : F (Path.Homotopic.Quotient.refl x) + F (Path.Homotopic.Quotient.refl x) =
        F (Path.Homotopic.Quotient.refl x) := by
      rw [← hF, Path.Homotopic.Quotient.refl_trans]
    rw [hF, hF, add_left_comm, h, add_eq_right.1 h1, add_zero]
  let q : ∀ y, Path.Homotopic.Quotient x y := fun y =>
    Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath x y)
  let s₀ : ∀ y, Path y y → ZMod 2 := fun y γ =>
    F ((q y).trans ((Path.Homotopic.Quotient.mk γ).trans (q y).symm))
  have hs : s₀ ∈ signClasses Y := by
    refine ⟨fun y γ δ h => by simp only [s₀, Path.Homotopic.Quotient.eq.2 h], fun y γ δ => ?_,
      fun y z p γ => ?_⟩
    · simp only [s₀, ← hF, Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.trans_assoc]
      rw [← Path.Homotopic.Quotient.trans_assoc (q y).symm (q y),
        Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.refl_trans]
    · have e := hconj ((q y).trans ((Path.Homotopic.Quotient.mk p).trans (q z).symm))
        ((q z).trans ((Path.Homotopic.Quotient.mk γ).trans (q z).symm))
      have hr : (((q y).trans ((Path.Homotopic.Quotient.mk p).trans (q z).symm)).symm) =
          (q z).trans ((Path.Homotopic.Quotient.mk p).symm.trans (q y).symm) := by
        generalize ha : (q y).trans ((Path.Homotopic.Quotient.mk p).trans (q z).symm) = a
        have hb : a.trans ((q z).trans ((Path.Homotopic.Quotient.mk p).symm.trans (q y).symm)) =
            Path.Homotopic.Quotient.refl x := by
          simp only [← ha, Path.Homotopic.Quotient.trans_assoc]
          rw [← Path.Homotopic.Quotient.trans_assoc (q z).symm (q z),
            Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.refl_trans,
            ← Path.Homotopic.Quotient.trans_assoc (Path.Homotopic.Quotient.mk p),
            Path.Homotopic.Quotient.trans_symm, Path.Homotopic.Quotient.refl_trans,
            Path.Homotopic.Quotient.trans_symm]
        calc a.symm = a.symm.trans (Path.Homotopic.Quotient.refl x) :=
              (Path.Homotopic.Quotient.trans_refl _).symm
          _ = _ := by rw [← hb, ← Path.Homotopic.Quotient.trans_assoc,
              Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.refl_trans]
      simp only [s₀, Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
        Path.Homotopic.Quotient.trans_assoc]
      simp only [hr, Path.Homotopic.Quotient.trans_assoc] at e
      rw [← Path.Homotopic.Quotient.trans_assoc (q z).symm (q z),
        Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.refl_trans,
        ← Path.Homotopic.Quotient.trans_assoc (q z).symm (q z), Path.Homotopic.Quotient.symm_trans,
        Path.Homotopic.Quotient.refl_trans] at e
      exact e
  refine ⟨⟨s₀, hs⟩, fun γ => ?_, fun s' h' => ?_⟩
  · exact hconj (q x) (Path.Homotopic.Quotient.mk γ)
  · refine Subtype.ext (funext fun y => funext fun γ => ?_)
    rw [← s'.2.2.2 x y (PathConnectedSpace.somePath x y) γ, h']
    show F _ = F _
    simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
      Path.Homotopic.Quotient.trans_assoc]
    rfl

/-- The empty set has no dual classes and the whole space has all. -/
theorem dualClasses_empty_univ (Y : Type*) [TopologicalSpace Y] :
    dualClasses (∅ : Set Y) = ⊥ ∧ dualClasses (univ : Set Y) = ⊤ := by
  refine ⟨le_antisymm (fun s hs => ?_) bot_le, le_antisymm le_top fun s _ x γ h => ?_⟩
  · rw [AddSubgroup.mem_bot]
    exact Subtype.ext (funext fun x => funext fun γ => hs x γ (by simp))
  · exact absurd (h ⟨0, γ.source⟩) (by simp)

/-- The dual classes of a larger hypersurface are more. -/
theorem dualClasses_mono {Y : Type*} [TopologicalSpace Y] {D D' : Set Y} (h : D ⊆ D') :
    dualClasses D ≤ dualClasses D' :=
  fun _ hs x γ hγ => hs x γ (hγ.trans (compl_subset_compl.2 h))

/-! ### The trivial group gives determinant one -/

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {Y : Type*} [TopologicalSpace Y]
  [ChartedSpace H Y] {K w : Set Y} {A : BifoldAtlas n I Y K}

theorem isCompatible_mono {P Q : BifoldBundle A} {R R' : Set Y} {L : SpinLift P R}
    {L' : SpinLift Q R'} {T T' : Set Y} {τ : FrameZeroForm A} (h : L.IsCompatible L' T τ)
    (hT : T' ⊆ T) : L.IsCompatible L' T' τ := by
  obtain ⟨u, h1, h2, h3⟩ := h
  exact ⟨u, fun p hp q hq x hx y hy e he => h1 p hp q hq x hx y hy e (hT he),
    fun p hp p' hp' q hq q' hq' x hx x' hx' y hy y' hy' e1 e2 e3 he =>
      h2 p hp p' hp' q hq q' hq' x hx x' hx' y hy y' hy' e1 e2 e3 (hT he),
    fun p hp q hq U ψ hl => (h3 p hp q hq U ψ hl).mono fun r hr => ⟨hr.1, hr.2.1, hT hr.2.2⟩⟩

/-- For the trivial group the isomorphisms are those of determinant one. -/
theorem isTwistedIso_bot (hR : IsOpen (univ \ (K ∪ w))) (c c' : MarkedConnection A univ w)
    (τ : FrameZeroForm A) : IsTwistedIso ⊥ c c' τ ↔ c.IsIso c' τ := by
  constructor
  · rintro ⟨h1, h2, s, hs, h3⟩
    rw [AddSubgroup.mem_bot] at hs
    subst hs
    exact ⟨h1, h2, (h3 _ hR subset_rfl).2 fun _ _ _ => rfl⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, h2, 0, AddSubgroup.mem_bot.2 rfl, fun N _ hN =>
      ⟨fun _ _ _ _ => rfl, fun _ => isCompatible_mono h3 hN⟩⟩

/-- A larger group has more isomorphisms. -/
theorem isTwistedIso_mono {φ ψ : AddSubgroup (signClasses Y)} (hφ : φ ≤ ψ)
    {c c' : MarkedConnection A univ w} {τ : FrameZeroForm A} (h : IsTwistedIso φ c c' τ) :
    IsTwistedIso ψ c c' τ := by
  obtain ⟨h1, h2, s, hs, h3⟩ := h
  exact ⟨h1, h2, s, hφ hs, h3⟩

/-! ### The circle -/

open CircleModel

/-- The winding number modulo two, as a class. -/
def circleClass : signClasses Circle :=
  ⟨fun _ γ => (winding γ : ZMod 2), winding_parity⟩

theorem circleClass_onceAround : circleClass.1 1 onceAround = 1 := winding_onceAround

/-- The class of the circle is dual to a point and is not zero. -/
theorem circleClass_mem : circleClass ∈ dualClasses {Circle.exp 0} ∧
    circleClass ∉ dualClasses (∅ : Set Circle) ∧ ¬ VanishesOn circleClass univ := by
  refine ⟨fun x γ h => ?_, fun h => ?_, fun h => ?_⟩
  · show (winding γ : ZMod 2) = 0
    simp [winding_eq_zero γ (a := 0) fun h' => h h' rfl]
  · have := h 1 onceAround (by simp)
    simp [circleClass_onceAround] at this
  · have := h 1 onceAround (subset_univ _)
    simp [circleClass_onceAround] at this


/-- On the circle a class is fixed by its value on the loop once around: `H¹` is `0` and the class
of the winding number. -/
theorem apply_eq_winding (s : signClasses Circle) (x : Circle) (γ : Path x x) :
    s.1 x γ = (winding γ : ZMod 2) * s.1 1 onceAround :=
  CircleClasses.apply_eq s.2.1 s.2.2.1 s.2.2.2 γ

/-- The dual of a point of the circle is the group that the class of the winding number
generates. -/
theorem dualClasses_point :
    dualClasses {Circle.exp 0} = AddSubgroup.zmultiples circleClass := by
  refine le_antisymm (fun s _ => ?_) (AddSubgroup.zmultiples_le.2 circleClass_mem.1)
  refine AddSubgroup.mem_zmultiples_iff.2 ⟨((s.1 1 onceAround).val : ℤ), Subtype.ext ?_⟩
  funext x γ
  rw [apply_eq_winding s x γ]
  simp [circleClass, mul_comm]

/-! ### The rotation by the angle -/

/-- On an open set the rotation by the angle lifts exactly when the class of the circle vanishes
there: the class is its obstruction. -/
theorem hasObstruction_turn : HasObstruction circleLift circleLift turnFrames circleClass := by
  intro N _ _
  by_cases hN : N = univ
  · subst hN
    exact iff_of_false not_isCompatible_turn circleClass_mem.2.2
  · obtain ⟨a, ha⟩ : ∃ a, Circle.exp a ∉ N := by
      obtain ⟨z, hz⟩ := (ne_univ_iff_exists_notMem N).1 hN
      exact ⟨(Complex.arg (z : ℂ)), by rwa [Circle.exp_arg]⟩
    refine iff_of_true (isCompatible_turn ha) fun x γ h => ?_
    show (winding γ : ZMod 2) = 0
    simp [winding_eq_zero γ (a := a) fun hh => ha (h hh)]

/-- The rotation by the angle is an isomorphism in the gauge group enlarged by the dual of a point
and none of determinant one. -/
theorem isTwistedIso_turn :
    IsTwistedIso (dualClasses {Circle.exp 0}) (circleConnection 0) (circleConnection (-1))
        turnFrames ∧
      ¬ IsTwistedIso (K := ∅) ⊥ (circleConnection 0) (circleConnection (-1)) turnFrames := by
  refine ⟨⟨isBundleIso_turn, carries_turn, circleClass, circleClass_mem.1, hasObstruction_turn⟩,
    ?_⟩
  intro h
  rw [isTwistedIso_bot (by simp)] at h
  exact not_isCompatible_turn (by simpa [circleConnection] using h.2.2)

/-! ### The three-torus -/

section Torus

open TorusTurn (angle angleMap torusConnection turnFrames torusLift firstLoop)
open TorusModel (cover)

/-- The parity of the winding of an angle of the three-torus. -/
def angleClass (k : Fin 3) : signClasses TorusModel.Torus :=
  ⟨fun _ γ => (winding (γ.map (TorusTurn.continuous_angle k)) : ZMod 2),
    fun m γ δ h => winding_parity.1 _ _ _ (h.map ⟨angle k, TorusTurn.continuous_angle k⟩),
    fun m γ δ => by
      simp only [Path.map_trans]
      exact winding_parity.2.1 _ _ _,
    fun m m' p γ => by
      simp only [Path.map_trans, ← Path.map_symm]
      exact winding_parity.2.2 _ _ _ _⟩

/-- The torus where the second angle is zero. -/
def secondTorus : Set TorusModel.Torus := {m | angle 1 m = 1}

/-- The class of an angle is dual to the torus where that angle is zero, and the class of the first
angle is not dual to the torus where the second is. -/
theorem angleClass_mem :
    (∀ k, angleClass k ∈ dualClasses {m | angle k m = 1}) ∧
      angleClass 0 ∉ dualClasses secondTorus := by
  refine ⟨fun k m γ hγ => ?_, fun h => ?_⟩
  · show (winding (γ.map (TorusTurn.continuous_angle k)) : ZMod 2) = 0
    rw [winding_eq_zero _ (a := 0) (by
      rintro ⟨t, ht⟩
      exact hγ ⟨t, rfl⟩ (show angle k (γ t) = 1 by simpa using ht)), Int.cast_zero]
  · have e : (winding (angleMap firstLoop) : ZMod 2) = 0 :=
      h _ firstLoop (range_subset_iff.2 TorusTurn.winding_firstLoop.2)
    simp [TorusTurn.winding_firstLoop.1] at e

/-- The turn of the frames of the three-torus by the first angle is no isomorphism in the gauge
group enlarged by the dual of the torus across the second direction, although that group is not
zero: its obstruction, the class of the first angle, is not in the group. -/
theorem not_isTwistedIso_secondTorus :
    ¬ IsTwistedIso (dualClasses secondTorus) (torusConnection 0) (torusConnection (-1))
      turnFrames := by
  rintro ⟨-, -, s, hs, h⟩
  have hN : IsOpen secondTorusᶜ :=
    (isClosed_eq (TorusTurn.continuous_angle 1) continuous_const).isOpen_compl
  have hc := (h _ hN fun m _ => ⟨trivial, by simp⟩).2 hs
  have e := TorusTurn.even_winding_of_isCompatible hc firstLoop
    (range_subset_iff.2 TorusTurn.winding_firstLoop.2)
  simp [TorusTurn.winding_firstLoop.1] at e

/-- Quaternions over the turn that depend continuously on the point make it lift. -/
theorem isCompatible_of_continuousOn {N : Set TorusModel.Torus} (G : TorusModel.Torus → ℍ[ℝ])
    (hG : ∀ x : Coord 3, cover x ∈ N → LiftsRotation (G (cover x)) (rotation (x 0)))
    (hc : ContinuousOn (fun x => G (cover x)) (cover ⁻¹' N)) :
    torusLift.IsCompatible torusLift N turnFrames := by
  refine ⟨fun _ _ x _ => G (cover x), fun p _ q _ x _ y _ _ hx => ?_,
    fun p _ p' _ q _ q' _ x _ x' _ y _ y' _ e _ _ _ => ?_, fun p _ q _ U ψ _ =>
      hc.mono fun r hr => hr.2.2⟩
  · exact (one_mul (rotation (x 0))).symm ▸ hG x hx
  · exact (mul_one _).trans ((congrArg G e.symm).trans (one_mul _).symm)

/-- If the first angle winds evenly along the loops of an open set, the turn lifts there. -/
theorem isCompatible_of_even {N : Set TorusModel.Torus} (hN : IsOpen N)
    (h : ∀ (m : TorusModel.Torus) (γ : Path m m), range γ ⊆ N →
      ((winding (angleMap γ) : ℤ) : ZMod 2) = 0) :
    torusLift.IsCompatible torusLift N turnFrames := by
  let rep (m : N) : N := Quotient.out (Quotient.mk (pathSetoid N) m)
  have hrep (m : N) : Joined (rep m) m := Quotient.mk_out (s := pathSetoid N) m
  let a (m : N) : ℝ := Complex.arg (angle 0 m : ℂ)
  have ha (m : N) : Circle.exp (a m) = angle 0 m := Circle.exp_arg _
  choose θ Γ hθ hΓ using fun m : N => exists_lift (((hrep m).somePath.map
    continuous_subtype_val).map (TorusTurn.continuous_angle 0)) (a (rep m)) (ha _)
  have key (m r : N) (hr : r = rep m) (q : Path r m) (b : ℝ) (Δ : Path (a r) b)
      (hΔ : ∀ t, Circle.exp (Δ t) = angle 0 (q t)) : halfAngle b = halfAngle (θ m) := by
    subst hr
    have he : Circle.exp (b - θ m) = 1 := by
      have h1 := (hΔ 1).trans (congrArg (fun z : N => angle 0 z) q.target)
      rw [Δ.target] at h1
      rw [Circle.exp_sub, h1, hθ, div_self']
    let Γ' : Path b (a (rep m) + (b - θ m)) :=
      ((Γ m).symm.map (f := fun r => r + (b - θ m)) (by fun_prop)).cast (by ring) rfl
    let δ : Path (rep m : TorusModel.Torus) (rep m) :=
      (q.trans (hrep m).somePath.symm).map continuous_subtype_val
    have hw : HasWinding (angleMap δ) (b - θ m) := by
      refine ⟨a (rep m), _, Δ.trans Γ', fun t => ?_, by ring⟩
      have hs (t) : Circle.exp ((Γ m).symm t + (b - θ m)) =
          angle 0 ((hrep m).somePath.symm t) := by
        rw [Circle.exp_add, he, mul_one]
        exact hΓ m _
      show Circle.exp (Δ.trans Γ' t) = angle 0 (q.trans (hrep m).somePath.symm t)
      simp only [Path.trans_apply]
      split_ifs
      · exact hΔ _
      · exact hs _
    have e := (hasWinding_iff hw _).1 (hasWinding_winding (angleMap δ))
    have e2 := h _ δ (by rintro _ ⟨t, rfl⟩; exact Subtype.property _)
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at e2
    rw [show b = θ m + winding (angleMap δ) * (2 * Real.pi) by linarith, TorusTurn.halfAngle_turns,
      if_pos (even_iff_two_dvd.2 (by exact_mod_cast e2))]
  let G (z : TorusModel.Torus) : ℍ[ℝ] := open Classical in
    if h : z ∈ N then halfAngle (θ ⟨z, h⟩) else 1
  have hG (z : TorusModel.Torus) (h : z ∈ N) : G z = halfAngle (θ ⟨z, h⟩) := dif_pos h
  refine isCompatible_of_continuousOn G (fun x hx => ?_) fun x hx => ?_
  · rw [hG _ hx, ← rotation_periodic ((hθ ⟨cover x, hx⟩).trans (TorusTurn.angle_cover x 0))]
    exact liftsRotation_halfAngle _
  · refine ContinuousAt.continuousWithinAt ?_
    have hx' : cover ⁻¹' N ∈ 𝓝 x := (hN.preimage TorusModel.contMDiff_cover.continuous).mem_nhds hx
    obtain ⟨ε, hε, hB⟩ := Metric.mem_nhds_iff.1 hx'
    have hc : Continuous fun y : Coord 3 => halfAngle (θ ⟨cover x, hx⟩ + (y 0 - x 0)) :=
      continuous_halfAngle.comp (continuous_const.add
        ((PiLp.continuous_apply 2 _ 0).sub continuous_const))
    refine hc.continuousAt.congr ?_
    filter_upwards [Metric.ball_mem_nhds x hε] with y hy
    have hs (t : unitInterval) : Path.segment x y t ∈ Metric.ball x ε :=
      (convex_ball x ε).segment_subset (Metric.mem_ball_self hε) hy
        (by rw [← Path.range_segment]; exact ⟨t, rfl⟩)
    let s : Path (⟨cover x, hx⟩ : N) ⟨cover y, hB hy⟩ :=
      { toFun := fun t => ⟨cover (Path.segment x y t), hB (hs t)⟩
        continuous_toFun := (TorusModel.contMDiff_cover.continuous.comp
          (Path.segment x y).continuous).subtype_mk _
        source' := Subtype.ext (congrArg cover (Path.segment x y).source)
        target' := Subtype.ext (congrArg cover (Path.segment x y).target) }
    rw [hG _ (hB hy)]
    refine key _ (rep ⟨cover x, hx⟩) (congrArg Quotient.out (Quotient.sound ⟨s⟩))
      ((hrep _).somePath.trans s) _ ((Γ _).trans (Path.segment _ _)) fun t => ?_
    have hseg (t : unitInterval) : Circle.exp (Path.segment (θ ⟨cover x, hx⟩)
        (θ ⟨cover x, hx⟩ + (y 0 - x 0)) t) = angle 0 (s t) := by
      have e : Circle.exp (θ ⟨cover x, hx⟩) = Circle.exp (x 0) :=
        (hθ _).trans (TorusTurn.angle_cover x 0)
      show _ = angle 0 (cover (Path.segment x y t))
      rw [TorusTurn.angle_cover, TorusTurn.segment_coord, Path.segment_apply,
        AffineMap.lineMap_apply_module, show (1 - (t : ℝ)) • θ ⟨cover x, hx⟩ +
          (t : ℝ) • (θ ⟨cover x, hx⟩ + (y 0 - x 0)) = θ ⟨cover x, hx⟩ + t * (y 0 - x 0) by
            simp only [smul_eq_mul]; ring, Circle.exp_add, e, ← Circle.exp_add]
      congr 1
      ring
    simp only [Path.trans_apply]
    split_ifs
    · exact hΓ _ _
    · exact hseg _

/-- The turn is an isomorphism in the gauge group enlarged by the dual of the torus where the first
angle is zero: on an open set it lifts exactly when the first angle winds evenly along the loops
there. -/
theorem isTwistedIso_firstTorus :
    IsTwistedIso (dualClasses {m | angle 0 m = 1}) (torusConnection 0) (torusConnection (-1))
      turnFrames :=
  ⟨TorusTurn.isBundleIso_turn, TorusTurn.carries_turn, angleClass 0, angleClass_mem.1 0,
    fun _ hN _ => ⟨fun h _ γ hγ => TorusTurn.even_winding_of_isCompatible h γ hγ,
      fun h => isCompatible_of_even hN h⟩⟩

end Torus

/-- **The twisted three-torus.**  The bundle is twisted along a circle that meets the torus where
the third coordinate is an integer once.  Two of its flat connections are joined by no isomorphism
of determinant one, but by one in the gauge group enlarged by the dual of that torus. -/
theorem exists_pair_twistedTorus :
    ∃ c c' : MarkedConnection InstantonFloer.Admissible.TorusModel.atlas univ
        GaugeAnalysis.TwistedTorus.dualCircle,
      (∀ d ∈ [c, c'], d.form ∈ criticalForms InstantonFloer.Admissible.TorusModel.metric
        ([] : Perturbation _ univ GaugeAnalysis.TwistedTorus.dualCircle) d.spin) ∧
      (∃ τ, IsTwistedIso (dualClasses GaugeAnalysis.TwistedTorus.thirdTorus) c c' τ) ∧
        ∀ τ, ¬ c.IsIso c' τ := by
  obtain ⟨c, c', h, h', ht, hn⟩ := GaugeAnalysis.TwistedTorus.exists_pair_identified
  exact ⟨c, c', by simp [h.1, h'.1], ht, hn⟩

end FarTopology.Excision.SignClassSanity

end
