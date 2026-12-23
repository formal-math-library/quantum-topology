/-
Tests for isotopy through a subgroup of homeomorphisms.
-/
import Canon.Topology.IsotopyClasses
import Canon.Topology.Isotopy
import Canon.Lemmas.Topology.Isotopy
import Canon.Lemmas.Topology.AlexanderTrick
import Canon.Lemmas.Topology.DiscTwist
import Canon.Lemmas.Topology.SphereCone
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.UnitInterval
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Connected.TotallyDisconnected
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Logic.Equiv.Bool

/-!
# Tests for `Homeomorph.isotopicToOne`

* Link: isotopy through the group of all homeomorphisms is isotopy of homeomorphisms in the
  sense of `Homeomorph.IsotopicB` (`isotopicThrough_top_iff`).
* On the two-point discrete space nothing moves (`isotopicThrough_bool_iff`).  On the real line
  the unit translation is isotopic to the identity (`addRight_mem_isotopicToOne`), the
  reflection is not (`not_neg_isotopicThrough_top`, `mk_neg_ne_one`).
* Every stage is constrained: the unit translation is not isotopic to the identity through the
  group of translations by integers (`not_addRight_isotopicThrough_zpowers`); in that group only
  the identity is isotopic to the identity (`isotopicToOne_zpowers_addRight`).
* Relative isotopy: for the group of the homeomorphisms that map a discrete set `P` onto itself
  and fix a set `A` pointwise, the members isotopic to the identity through the group are those
  isotopic to the identity relative to `P ∪ A` (`mem_isotopicToOne_iff_rel`).
* The Alexander trick: in the group of the homeomorphisms of a closed ball that fix its boundary
  sphere pointwise, every member is isotopic to the identity (`isotopicToOne_ball`).
* The disc with two punctures: in the group of the homeomorphisms of the closed unit disc that
  fix the boundary circle pointwise and preserve the set of two marked points, the half twist
  exchanging the marked points is not isotopic to the identity
  (`exists_halfTwist_notMem_isotopicToOne`).
* The annulus: in the group of the homeomorphisms of the closed unit disc that fix its boundary
  circle and the disc of radius `1/2` pointwise, the full twist of the annulus in between is not
  isotopic to the identity (`exists_fullTwist_notMem_isotopicToOne`).
* The members isotopic to the identity form a normal subgroup (`conj_mem_isotopicToOne`), and
  isotopy classes multiply by composing representatives (`mk_mul_mk`).
* From the sphere to the ball: homeomorphisms of a closed ball that agree on its boundary sphere
  have the same isotopy class (`mk_eq_mk_ball_of_eqOn_sphere`); more generally, if their
  restrictions to the sphere are homeomorphisms of the sphere with the same isotopy class, they
  have the same isotopy class (`mk_eq_mk_ball_of_mk_eq_mk_sphere`).
-/

namespace Homeomorph

namespace IsotopyClassesSanity

open scoped unitInterval

/-- The stage at time `t` of an isotopy through `G` is the function of a member of `G`. -/
theorem stage_mem {X : Type*} [TopologicalSpace X] {G : Subgroup (X ≃ₜ X)} {f g : X ≃ₜ X}
    (F : ContinuousMap.HomotopyWith (f : C(X, X)) (g : C(X, X))
      fun h => ∃ k ∈ G, (k : C(X, X)) = h) (t : I) :
    ∃ k ∈ G, ∀ x, k x = F (t, x) := by
  obtain ⟨k, hk, hkF⟩ := F.prop t
  exact ⟨k, hk, fun x => congrArg (fun φ : C(X, X) => φ x) hkF⟩

/-- Link with isotopy of homeomorphisms: for self-homeomorphisms of one space, isotopy through
the group of all homeomorphisms is isotopy in the sense of `Homeomorph.IsotopicB`. -/
theorem isotopicThrough_top_iff {X : Type*} [TopologicalSpace X] (f g : X ≃ₜ X) :
    IsotopicThrough ⊤ f g ↔ f.IsotopicB g := by
  rw [isotopicThrough_iff, isotopic_iff]
  constructor
  · rintro ⟨F, h0, h1, hF⟩
    refine ⟨F, h0, h1, fun t => ?_⟩
    obtain ⟨k, -, hk⟩ := hF t
    have h : (fun x => F (t, x)) = k := funext fun x => (hk x).symm
    rw [h]
    exact k.isHomeomorph
  · rintro ⟨F, h0, h1, hF⟩
    exact ⟨F, h0, h1, fun t => ⟨(hF t).homeomorph _, Subgroup.mem_top _, fun x => rfl⟩⟩

/-- On a discrete space an isotopy cannot move anything: two homeomorphisms of `Bool` are
isotopic through the full group only if they are equal. -/
theorem isotopicThrough_bool_iff (f g : Bool ≃ₜ Bool) :
    IsotopicThrough ⊤ f g ↔ f = g := by
  constructor
  · rintro ⟨F⟩
    ext x
    have hc : Continuous fun t : I => F (t, x) := by fun_prop
    have h := PreconnectedSpace.constant (inferInstance : PreconnectedSpace I) hc
      (x := (0 : I)) (y := (1 : I))
    simpa using h
  · rintro rfl
    exact IsotopicThrough.refl (Subgroup.mem_top f)

/-- The swap of the two points of `Bool` is not isotopic to the identity. -/
theorem not_isotopicThrough_boolNot :
    ¬ IsotopicThrough ⊤ (Homeomorph.ofDiscrete Equiv.boolNot) (1 : Bool ≃ₜ Bool) := by
  rw [isotopicThrough_bool_iff]
  intro h
  have := congrArg (fun φ : Bool ≃ₜ Bool => φ true) h
  simp [Homeomorph.ofDiscrete] at this

/-- A translation of the real line is isotopic to the identity through all homeomorphisms:
slide it back. -/
theorem addRight_isotopicThrough_top :
    IsotopicThrough ⊤ (Homeomorph.addRight (1 : ℝ)) 1 := by
  refine ⟨{ toFun := fun p => p.2 + (1 - (p.1 : ℝ))
            continuous_toFun := by fun_prop
            map_zero_left := fun x => by simp
            map_one_left := fun x => by simp
            prop' := fun t => ⟨Homeomorph.addRight (1 - (t : ℝ)), Subgroup.mem_top _, ?_⟩ }⟩
  ext x
  simp

/-- The reflection `x ↦ -x` of the real line is not isotopic to the identity: along an isotopy
the difference of the images of `1` and `0` would have to vanish at some time. -/
theorem not_neg_isotopicThrough_top :
    ¬ IsotopicThrough ⊤ (Homeomorph.neg ℝ) 1 := by
  rintro ⟨F⟩
  have hc : Continuous fun t : I => F (t, 1) - F (t, 0) := by fun_prop
  have h0 : (fun t : I => F (t, 1) - F (t, 0)) 0 = -1 := by simp
  have h1 : (fun t : I => F (t, 1) - F (t, 0)) 1 = 1 := by simp
  obtain ⟨t, ht⟩ : ∃ t : I, F (t, 1) - F (t, 0) = 0 := by
    have := intermediate_value_univ (0 : I) 1 hc
    simp only at h0 h1
    rw [h0, h1] at this
    exact this ⟨by norm_num, by norm_num⟩
  obtain ⟨k, -, hk⟩ := stage_mem F t
  have : k 1 = k 0 := by rw [hk, hk]; linarith
  exact one_ne_zero (k.injective this)

/-- The integer powers of the unit translation of the real line are the translations by
integers. -/
theorem zpow_addRight_apply (n : ℤ) (x : ℝ) :
    (Homeomorph.addRight (1 : ℝ) ^ n) x = x + n := by
  induction n using Int.induction_on generalizing x with
  | zero => simp
  | succ k ih =>
    rw [zpow_add_one]
    change (Homeomorph.addRight (1 : ℝ) ^ (k : ℤ)) (x + 1) = _
    rw [ih]
    push_cast
    ring
  | pred k ih =>
    rw [zpow_sub_one]
    change (Homeomorph.addRight (1 : ℝ) ^ (-(k : ℤ))) ((Homeomorph.addRight (1 : ℝ)).symm x) = _
    rw [ih, Homeomorph.addRight_symm]
    simp
    ring

/-- Isotopy through a subgroup constrains every stage: the unit translation of the real line is
isotopic to the identity through all homeomorphisms, yet not through the group of translations
by integers, because the image of `0` would have to pass through `1/2`. -/
theorem not_addRight_isotopicThrough_zpowers :
    ¬ IsotopicThrough (Subgroup.zpowers (Homeomorph.addRight (1 : ℝ)))
      (Homeomorph.addRight (1 : ℝ)) 1 := by
  rintro ⟨F⟩
  have hc : Continuous fun t : I => F (t, 0) := by fun_prop
  have h0 : (fun t : I => F (t, 0)) 0 = 1 := by simp
  have h1 : (fun t : I => F (t, 0)) 1 = 0 := by simp
  obtain ⟨t, ht⟩ : ∃ t : I, F (t, 0) = 1 / 2 := by
    have := intermediate_value_univ (1 : I) 0 hc
    simp only at h0 h1
    rw [h1, h0] at this
    exact this ⟨by norm_num, by norm_num⟩
  obtain ⟨k, hkG, hk⟩ := stage_mem F t
  obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.1 hkG
  rw [← hk, zpow_addRight_apply, zero_add] at ht
  have h2 : (2 * n : ℤ) = 1 := by
    have : (2 : ℝ) * n = 1 := by rw [ht]; norm_num
    exact_mod_cast this
  omega

/-- Let every member of `G` map a discrete set `P` into itself.  Then an isotopy through `G`
from a homeomorphism to the identity keeps every point of `P` fixed at all times. -/
theorem isotopicThrough_one_iff_rel {X : Type*} [TopologicalSpace X] {G : Subgroup (X ≃ₜ X)}
    {P : Set X} (hP : IsDiscrete P) (hG : ∀ k ∈ G, Set.MapsTo k P P) (f : X ≃ₜ X) :
    IsotopicThrough G f 1 ↔ ∃ F : C(I × X, X), (∀ x, F (0, x) = f x) ∧ (∀ x, F (1, x) = x) ∧
      (∀ t, ∃ k ∈ G, ∀ x, k x = F (t, x)) ∧ ∀ t, ∀ x ∈ P, F (t, x) = x := by
  rw [isotopicThrough_iff]
  constructor
  · rintro ⟨F, h0, h1, hF⟩
    refine ⟨F, h0, h1, hF, fun t x hx => ?_⟩
    have hc : Continuous fun s : I => F (s, x) := by fun_prop
    have hmaps : ∀ s : I, F (s, x) ∈ P := by
      intro s
      obtain ⟨k, hk, hkF⟩ := hF s
      rw [← hkF]
      exact hG k hk hx
    have h := isPreconnected_univ.constant_of_mapsTo hP hc.continuousOn (fun s _ => hmaps s)
      (Set.mem_univ t) (Set.mem_univ (1 : I))
    exact h.trans (h1 x)
  · rintro ⟨F, h0, h1, hF, -⟩
    exact ⟨F, h0, h1, hF⟩

/-- Relative isotopy.  Let `G` be the group of the homeomorphisms of `X` that map a discrete set
`P` onto itself and fix every point of a set `A`.  A member of `G` is isotopic to the identity
through `G` exactly when it is isotopic to the identity relative to `P ∪ A`: by a homotopy whose
stages are homeomorphisms that fix every point of `P ∪ A`. -/
theorem mem_isotopicToOne_iff_rel {X : Type*} [TopologicalSpace X] {G : Subgroup (X ≃ₜ X)}
    {A P : Set X} (hP : IsDiscrete P)
    (hG : ∀ h : X ≃ₜ X, h ∈ G ↔ h '' P = P ∧ ∀ x ∈ A, h x = x) (g : G) :
    g ∈ isotopicToOne G ↔ ∃ F : C(I × X, X), (∀ x, F (0, x) = (g : X ≃ₜ X) x) ∧
      (∀ x, F (1, x) = x) ∧
      (∀ t, IsHomeomorph fun x => F (t, x)) ∧ ∀ t, ∀ x ∈ P ∪ A, F (t, x) = x := by
  have hmaps : ∀ k ∈ G, Set.MapsTo k P P := fun k hk x hx => by
    rw [← ((hG k).1 hk).1]
    exact Set.mem_image_of_mem _ hx
  rw [mem_isotopicToOne, isotopicThrough_one_iff_rel hP hmaps]
  constructor
  · rintro ⟨F, h0, h1, hF, hfix⟩
    refine ⟨F, h0, h1, fun t => ?_, fun t x hx => ?_⟩
    · obtain ⟨k, -, hk⟩ := hF t
      have h : (fun x => F (t, x)) = k := funext fun x => (hk x).symm
      rw [h]
      exact k.isHomeomorph
    · rcases hx with hx | hx
      · exact hfix t x hx
      · obtain ⟨k, hkG, hk⟩ := hF t
        rw [← hk]
        exact ((hG k).1 hkG).2 x hx
  · rintro ⟨F, h0, h1, hF, hfix⟩
    refine ⟨F, h0, h1, fun t => ⟨(hF t).homeomorph _, (hG _).2 ⟨?_, fun x hx => ?_⟩,
      fun x => rfl⟩, fun t x hx => hfix t x (Or.inl hx)⟩
    · ext y
      constructor
      · rintro ⟨x, hx, rfl⟩
        change F (t, x) ∈ P
        rw [hfix t x (Or.inl hx)]
        exact hx
      · intro hy
        exact ⟨y, hy, hfix t y (Or.inl hy)⟩
    · exact hfix t x (Or.inr hx)

/-- Value: the group of translations of the real line by integers is discrete, so none of its
members except the identity is isotopic to the identity through it. -/
theorem isotopicToOne_zpowers_addRight :
    isotopicToOne (Subgroup.zpowers (Homeomorph.addRight (1 : ℝ))) = ⊥ := by
  refine eq_bot_iff.2 fun g hg => ?_
  have hP : IsDiscrete (Set.range ((↑) : ℤ → ℝ)) :=
    Int.isClosedEmbedding_coe_real.isEmbedding.isInducing.isDiscrete_range
  have hG : ∀ k ∈ Subgroup.zpowers (Homeomorph.addRight (1 : ℝ)),
      Set.MapsTo k (Set.range ((↑) : ℤ → ℝ)) (Set.range ((↑) : ℤ → ℝ)) := by
    rintro k hk _ ⟨m, rfl⟩
    obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.1 hk
    exact ⟨m + n, by rw [zpow_addRight_apply]; push_cast; ring⟩
  obtain ⟨F, h0, -, -, hfix⟩ := (isotopicThrough_one_iff_rel hP hG _).1 (mem_isotopicToOne.1 hg)
  have hg0 : (g : ℝ ≃ₜ ℝ) 0 = 0 := by
    rw [← h0]
    exact hfix 0 0 ⟨0, by simp⟩
  obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.1 g.2
  rw [← hn, zpow_addRight_apply, zero_add] at hg0
  have hn0 : n = 0 := by exact_mod_cast hg0
  rw [Subgroup.mem_bot]
  apply Subtype.ext
  rw [← hn, hn0, zpow_zero]
  rfl

/-- Value (the Alexander trick): in the group `G` of the homeomorphisms of the closed unit ball
of a real normed space that fix every point of the unit sphere, every member is isotopic to the
identity through `G`, so the group of isotopy classes is trivial. -/
theorem isotopicToOne_ball {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (G : Subgroup (Metric.closedBall (0 : E) 1 ≃ₜ Metric.closedBall (0 : E) 1))
    (hG : ∀ h, h ∈ G ↔ ∀ x : Metric.closedBall (0 : E) 1, ‖(x : E)‖ = 1 → h x = x) :
    isotopicToOne G = ⊤ := by
  refine eq_top_iff.2 fun h _ => ?_
  obtain ⟨F, h0, h1, hF, hfix⟩ :=
    Homeomorph.exists_isotopy_of_forall_norm_eq_one (h : _ ≃ₜ _) ((hG _).1 h.2)
  refine IsotopicThrough.symm (isotopicThrough_iff.2 ⟨F, h0, h1, fun t => ?_⟩)
  exact ⟨(hF t).homeomorph _, (hG _).2 fun x hx => hfix t x hx, fun x => rfl⟩

/-- Membership in the subgroup of members isotopic to the identity: the unit translation. -/
theorem addRight_mem_isotopicToOne :
    (⟨Homeomorph.addRight (1 : ℝ), Subgroup.mem_top _⟩ : (⊤ : Subgroup (ℝ ≃ₜ ℝ))) ∈
      isotopicToOne ⊤ :=
  addRight_isotopicThrough_top

/-- The reflection has a non-trivial isotopy class. -/
theorem mk_neg_ne_one :
    (QuotientGroup.mk (⟨Homeomorph.neg ℝ, Subgroup.mem_top _⟩ : (⊤ : Subgroup (ℝ ≃ₜ ℝ))) :
      (⊤ : Subgroup (ℝ ≃ₜ ℝ)) ⧸ isotopicToOne ⊤) ≠ 1 := by
  rw [← QuotientGroup.mk_one, Ne, mk_eq_mk_iff_isotopicThrough]
  exact not_neg_isotopicThrough_top

/-- The translation and the identity have the same isotopy class. -/
theorem mk_addRight_eq_one :
    (QuotientGroup.mk (⟨Homeomorph.addRight (1 : ℝ), Subgroup.mem_top _⟩ :
      (⊤ : Subgroup (ℝ ≃ₜ ℝ))) : (⊤ : Subgroup (ℝ ≃ₜ ℝ)) ⧸ isotopicToOne ⊤) = 1 := by
  rw [← QuotientGroup.mk_one, mk_eq_mk_iff_isotopicThrough]
  exact addRight_isotopicThrough_top

/-- The members isotopic to the identity form a normal subgroup, so that the isotopy classes
form a group: the conjugate of a member isotopic to the identity is isotopic to the identity. -/
theorem conj_mem_isotopicToOne {X : Type*} [TopologicalSpace X] (G : Subgroup (X ≃ₜ X))
    (g h : G) (hh : h ∈ isotopicToOne G) : g * h * g⁻¹ ∈ isotopicToOne G :=
  (isotopicToOne_normal (G := G)).conj_mem h hh g

/-- Isotopy classes multiply by composing representatives. -/
theorem mk_mul_mk {X : Type*} [TopologicalSpace X] (G : Subgroup (X ≃ₜ X)) (f g : G)
    (a b : G ⧸ isotopicToOne G) (ha : a = QuotientGroup.mk f) (hb : b = QuotientGroup.mk g) :
    a * b = QuotientGroup.mk (f * g) ∧
      ∀ x, ((f * g : G) : X ≃ₜ X) x = (f : X ≃ₜ X) ((g : X ≃ₜ X) x) := by
  rw [ha, hb]
  exact ⟨rfl, fun _ => rfl⟩

/-- The disc with two punctures.  Let `G` be the group of the homeomorphisms of the closed unit
disc that fix the unit circle pointwise and map the set of the two marked points `p = 1/4` and
`q = -1/4` onto itself.  The half twist about the origin, which is the point reflection
`z ↦ -z` on the disc of radius `1/2`, is a member of `G` that exchanges `p` and `q`, and it is
not isotopic to the identity through `G`: the isotopy classes of the twice-punctured disc do
not form the trivial group. -/
theorem exists_halfTwist_notMem_isotopicToOne
    (G : Subgroup (Metric.closedBall (0 : ℂ) 1 ≃ₜ Metric.closedBall (0 : ℂ) 1))
    (p q : Metric.closedBall (0 : ℂ) 1) (hp : (p : ℂ) = 1 / 4) (hq : (q : ℂ) = -1 / 4)
    (hG : ∀ k, k ∈ G ↔ (∀ x : Metric.closedBall (0 : ℂ) 1, ‖(x : ℂ)‖ = 1 → k x = x) ∧
      k '' {p, q} = {p, q}) :
    ∃ h : G, (∀ x : Metric.closedBall (0 : ℂ) 1, ‖(x : ℂ)‖ ≤ 1 / 2 →
        (((h : Metric.closedBall (0 : ℂ) 1 ≃ₜ Metric.closedBall (0 : ℂ) 1) x :
          Metric.closedBall (0 : ℂ) 1) : ℂ) = -x) ∧
      h ∉ isotopicToOne G := by
  have hc : ‖(0 : ℂ)‖ + 1 ≤ 1 := by simp
  set h := DiscTwist.homeo 0 1 one_pos hc Real.pi with hh
  have hneg : ∀ x : Metric.closedBall (0 : ℂ) 1, ‖(x : ℂ)‖ ≤ 1 / 2 → ((h x : _) : ℂ) = -x := by
    intro x hx
    rw [hh, DiscTwist.homeo_apply, DiscTwist.rotate_pi_of_le_half one_pos (by simpa using hx)]
    ring
  have hpq : h p = q := by
    apply Subtype.ext
    rw [hneg p (by rw [hp]; norm_num), hp, hq]
    ring
  have hqp : h q = p := by
    apply Subtype.ext
    rw [hneg q (by rw [hq]; norm_num), hp, hq]
    ring
  have hne : p ≠ q := by
    intro e
    have := congrArg (Subtype.val) e
    rw [hp, hq] at this
    norm_num at this
  have hmem : h ∈ G := by
    refine (hG h).2 ⟨fun x hx => Subtype.ext ?_, ?_⟩
    · rw [hh, DiscTwist.homeo_apply, DiscTwist.rotate_of_norm_eq_one one_pos hc Real.pi hx]
    · rw [Set.image_pair, hpq, hqp, Set.pair_comm]
  refine ⟨⟨h, hmem⟩, hneg, fun hiso => ?_⟩
  have hP : IsDiscrete ({p, q} : Set (Metric.closedBall (0 : ℂ) 1)) :=
    (Set.toFinite _).isDiscrete
  have hmaps : ∀ k ∈ G, Set.MapsTo k ({p, q} : Set (Metric.closedBall (0 : ℂ) 1)) {p, q} := by
    intro k hk x hx
    rw [← ((hG k).1 hk).2]
    exact Set.mem_image_of_mem _ hx
  obtain ⟨F, h0, -, -, hfix⟩ :=
    (isotopicThrough_one_iff_rel hP hmaps h).1 (mem_isotopicToOne.1 hiso)
  have e : h p = p := by rw [← h0 p, hfix 0 p (by simp)]
  exact hne (hpq.symm.trans e).symm

/-- The annulus. Let `G` be the group of the homeomorphisms of the closed unit disc that fix every
point of the unit circle and of the disc of radius `1/2`. The full twist of the annulus in between,
which turns its inner circle once round, is a member of `G`, and it is not isotopic to the identity
through `G`. -/
theorem exists_fullTwist_notMem_isotopicToOne
    (G : Subgroup (Metric.closedBall (0 : ℂ) 1 ≃ₜ Metric.closedBall (0 : ℂ) 1))
    (hG : ∀ k, k ∈ G ↔ ∀ x : Metric.closedBall (0 : ℂ) 1,
      ‖(x : ℂ)‖ ≤ 1 / 2 ∨ ‖(x : ℂ)‖ = 1 → k x = x) :
    ∃ h : G, (∀ x : Metric.closedBall (0 : ℂ) 1, 1 / 2 ≤ ‖(x : ℂ)‖ →
        (((h : Metric.closedBall (0 : ℂ) 1 ≃ₜ Metric.closedBall (0 : ℂ) 1) x :
          Metric.closedBall (0 : ℂ) 1) : ℂ) =
            x * Complex.exp ((4 * Real.pi * (1 - ‖(x : ℂ)‖) : ℝ) * Complex.I)) ∧
      h ∉ isotopicToOne G := by
  have hc : ‖(0 : ℂ)‖ + 1 ≤ 1 := by simp
  set h := DiscTwist.homeo 0 1 one_pos hc (2 * Real.pi) with hh
  have hform : ∀ x : Metric.closedBall (0 : ℂ) 1, 1 / 2 ≤ ‖(x : ℂ)‖ → ((h x : _) : ℂ) =
      x * Complex.exp ((4 * Real.pi * (1 - ‖(x : ℂ)‖) : ℝ) * Complex.I) := by
    intro x hx
    rw [hh, DiscTwist.homeo_apply, DiscTwist.rotate, sub_zero, zero_add,
      DiscTwist.profile_of_le_of_le one_pos hx (mem_closedBall_zero_iff.1 x.2)]
    congr 4
    ring
  have hmem : h ∈ G := by
    refine (hG h).2 fun x hx => Subtype.ext ?_
    rcases hx with hx | hx
    · rw [hh, DiscTwist.homeo_apply, DiscTwist.rotate_of_le_half one_pos _ (by simpa using hx)]
      simp [Complex.exp_two_pi_mul_I]
    · rw [hh, DiscTwist.homeo_apply, DiscTwist.rotate_of_norm_eq_one one_pos hc _ hx]
  refine ⟨⟨h, hmem⟩, hform, fun hiso => ?_⟩
  obtain ⟨F, h0, h1, hF⟩ := isotopicThrough_iff.1 (mem_isotopicToOne.1 hiso)
  have hp : ∀ s : I, ‖(((1 + s) / 2 : ℝ) : ℂ)‖ = (1 + s) / 2 := fun s => by
    rw [Complex.norm_real, Real.norm_of_nonneg (by linarith [s.2.1])]
  let p : I → Metric.closedBall (0 : ℂ) 1 := fun s => ⟨((1 + s) / 2 : ℝ),
    mem_closedBall_zero_iff.2 (by rw [hp]; linarith [s.2.2])⟩
  have hpc : Continuous p := by fun_prop
  have hne : ∀ q : I × I, (F (q.1, p q.2) : ℂ) ≠ 0 := by
    intro q e
    obtain ⟨k, hk, hkF⟩ := hF q.1
    have hk0 := (hG k).1 hk ⟨0, by simp⟩ (Or.inl (by norm_num))
    have e' : k (p q.2) = k ⟨0, by simp⟩ := by rw [hk0, hkF]; exact Subtype.ext e
    have := congrArg (fun x : Metric.closedBall (0 : ℂ) 1 => ‖(x : ℂ)‖) (k.injective e')
    simp only [norm_zero] at this
    linarith [hp q.2, q.2.2.1]
  have hfix : ∀ t, ∀ s ∈ ({0, 1} : Set I), F (t, p s) = p s := by
    intro t s hs
    obtain ⟨k, hk, hkF⟩ := hF t
    rw [← hkF]
    refine (hG k).1 hk _ ?_
    rcases hs with rfl | rfl
    · exact Or.inl (by simp [p])
    · exact Or.inr (by simp [p])
  let f₀ : C(I, ℂ) := ⟨fun s => (Real.log ((1 + s) / 2) : ℂ) +
    (4 * Real.pi * (1 - (1 + s) / 2) : ℝ) * Complex.I, by
      have : ∀ s : I, (1 + s : ℝ) / 2 ≠ 0 := fun s => by linarith [s.2.1]
      fun_prop (disch := assumption)⟩
  let f₁ : C(I, ℂ) := ⟨fun s => (Real.log ((1 + s) / 2) : ℂ), by
      have : ∀ s : I, (1 + s : ℝ) / 2 ≠ 0 := fun s => by linarith [s.2.1]
      fun_prop (disch := assumption)⟩
  have hrel : f₀.HomotopicRel f₁ {0, 1} := by
    have hlog : ∀ s : I, Complex.exp (Real.log ((1 + s) / 2) : ℂ) = p s := fun s => by
      rw [← Complex.ofReal_exp, Real.exp_log (by linarith [s.2.1])]
    have hf₀ : ∀ s : I, (F (0, p s) : ℂ) = Complex.exp (f₀ s) := fun s => by
      rw [h0, hform _ (by rw [hp]; linarith [s.2.1]), hp, ← hlog, ← Complex.exp_add]
      rfl
    exact (Complex.isCoveringMap_exp.homotopicRel_iff_comp ⟨1, by simp, by simp [f₀, f₁]⟩).2
      ⟨{toFun := fun q => ⟨F (q.1, p q.2), hne q⟩
        continuous_toFun := by fun_prop
        map_zero_left := fun s => Subtype.ext (hf₀ s)
        map_one_left := fun s =>
          Subtype.ext ((congrArg Subtype.val (h1 (p s))).trans (hlog s).symm)
        prop' := fun t s hs => Subtype.ext (by
          show (F (t, p s) : ℂ) = Complex.exp (f₀ s)
          rw [← hf₀, hfix t s hs, hfix 0 s hs])}⟩
  have h2 : f₀ 0 = f₁ 0 := (hrel.some.eq_fst 0 (by simp)).symm.trans (hrel.some.eq_snd 0 (by simp))
  norm_num [f₀, f₁] at h2

section Ball

open SphereCone

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A homeomorphism of the closed unit ball is determined up to isotopy by what it does on the
unit sphere: two homeomorphisms of the ball that agree on the sphere have the same isotopy
class in the group of all homeomorphisms of the ball. -/
theorem mk_eq_mk_ball_of_eqOn_sphere
    (f g : Metric.closedBall (0 : E) 1 ≃ₜ Metric.closedBall (0 : E) 1)
    (hfg : ∀ x : Metric.closedBall (0 : E) 1, ‖(x : E)‖ = 1 → f x = g x) :
    (QuotientGroup.mk ⟨f, Subgroup.mem_top f⟩ :
      (⊤ : Subgroup (Metric.closedBall (0 : E) 1 ≃ₜ Metric.closedBall (0 : E) 1)) ⧸
        isotopicToOne ⊤) = QuotientGroup.mk ⟨g, Subgroup.mem_top g⟩ := by
  rw [mk_eq_mk_iff_isotopicThrough]
  have hk : ∀ x : Metric.closedBall (0 : E) 1, ‖(x : E)‖ = 1 → (f⁻¹ * g) x = x := by
    intro x hx
    change f.symm (g x) = x
    rw [← hfg x hx, Homeomorph.symm_apply_apply]
  obtain ⟨F, h0, h1, hF, -⟩ := Homeomorph.exists_isotopy_of_forall_norm_eq_one (f⁻¹ * g) hk
  have h1' : IsotopicThrough ⊤ (1 : Metric.closedBall (0 : E) 1 ≃ₜ Metric.closedBall (0 : E) 1)
      (f⁻¹ * g) :=
    isotopicThrough_iff.2 ⟨F, h0, h1, fun t =>
      ⟨(hF t).homeomorph _, Subgroup.mem_top _, fun x => rfl⟩⟩
  have h2 := (IsotopicThrough.refl (Subgroup.mem_top f)).mul h1'
  rwa [mul_one, mul_inv_cancel_left] at h2

/-- Isotopies extend from the sphere to the ball.  Take two homeomorphisms of the closed unit
ball of a real normed space whose restrictions to the unit sphere are homeomorphisms `φ` and
`ψ` of the sphere.  If `φ` and `ψ` have the same isotopy class, so do the two homeomorphisms of
the ball: an isotopy of the sphere extends radially to the ball, and a homeomorphism of the
ball is isotopic to the radial extension of its restriction to the sphere, by the Alexander
trick. -/
theorem mk_eq_mk_ball_of_mk_eq_mk_sphere
    (f g : Metric.closedBall (0 : E) 1 ≃ₜ Metric.closedBall (0 : E) 1)
    (φ ψ : Metric.sphere (0 : E) 1 ≃ₜ Metric.sphere (0 : E) 1)
    (hf : ∀ (x : Metric.closedBall (0 : E) 1) (hx : ‖(x : E)‖ = 1),
      (f x : E) = φ ⟨x, mem_sphere_zero_iff_norm.2 hx⟩)
    (hg : ∀ (x : Metric.closedBall (0 : E) 1) (hx : ‖(x : E)‖ = 1),
      (g x : E) = ψ ⟨x, mem_sphere_zero_iff_norm.2 hx⟩)
    (h : (QuotientGroup.mk ⟨φ, Subgroup.mem_top φ⟩ :
      (⊤ : Subgroup (Metric.sphere (0 : E) 1 ≃ₜ Metric.sphere (0 : E) 1)) ⧸ isotopicToOne ⊤) =
        QuotientGroup.mk ⟨ψ, Subgroup.mem_top ψ⟩) :
    (QuotientGroup.mk ⟨f, Subgroup.mem_top f⟩ :
      (⊤ : Subgroup (Metric.closedBall (0 : E) 1 ≃ₜ Metric.closedBall (0 : E) 1)) ⧸
        isotopicToOne ⊤) = QuotientGroup.mk ⟨g, Subgroup.mem_top g⟩ := by
  have hfφ := mk_eq_mk_ball_of_eqOn_sphere f (coneHomeomorph φ) fun x hx => Subtype.ext (by
    rw [hf x hx, coneHomeomorph_apply, cone_of_norm_eq_one _ hx])
  have hgψ := mk_eq_mk_ball_of_eqOn_sphere g (coneHomeomorph ψ) fun x hx => Subtype.ext (by
    rw [hg x hx, coneHomeomorph_apply, cone_of_norm_eq_one _ hx])
  rw [hfφ, hgψ, mk_eq_mk_iff_isotopicThrough]
  obtain ⟨Φ, h0, h1, hΦ⟩ := isotopicThrough_iff.1 (mk_eq_mk_iff_isotopicThrough.1 h)
  have hc : Continuous fun p : unitInterval × Metric.closedBall (0 : E) 1 =>
      cone (fun u => Φ (p.1, u)) (p.2 : E) :=
    (continuous_cone_family Φ.continuous).comp
      (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
  refine isotopicThrough_iff.2 ⟨⟨fun p => ⟨cone (fun u => Φ (p.1, u)) (p.2 : E),
    cone_mem_closedBall _ p.2.2⟩, hc.subtype_mk _⟩, fun x => Subtype.ext ?_,
    fun x => Subtype.ext ?_, fun t => ?_⟩
  · exact congrArg (fun k => cone k (x : E)) (funext h0)
  · exact congrArg (fun k => cone k (x : E)) (funext h1)
  · obtain ⟨k, -, hk⟩ := hΦ t
    exact ⟨coneHomeomorph k, Subgroup.mem_top _, fun x => Subtype.ext
      (congrArg (fun k => cone k (x : E)) (funext hk))⟩

end Ball

end IsotopyClassesSanity

end Homeomorph
