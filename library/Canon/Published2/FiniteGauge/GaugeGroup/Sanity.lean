import Canon.FiniteGauge.StateSpace
import Canon.Published2.FiniteGauge.GaugeGroup
import Mathlib.Topology.Separation.Lemmas

/-!
# Tests for the relative gauge group
-/

namespace Published2.GaugeGroupTest

open _root_.FiniteGauge Published2.FiniteGauge

variable {X : Type} {G : Type*} [Group G]

/-- Without a condition all functions are gauge transformations. -/
theorem relativeGaugeGroup_empty : relativeGaugeGroup G (∅ : Set X) = ⊤ := by
  ext k
  simp

/-- If everything is fixed only the constant function `1` is left. -/
theorem relativeGaugeGroup_univ : relativeGaugeGroup G (Set.univ : Set X) = ⊥ := by
  ext k
  simp [funext_iff, Subgroup.mem_bot]

/-- On two points, one of them fixed, a gauge transformation is an element of the group. -/
theorem natCard_relativeGaugeGroup_singleton :
    Nat.card (relativeGaugeGroup G ({0} : Set (Fin 2))) = Nat.card G :=
  Nat.card_congr
    { toFun k := k.1 1
      invFun g := ⟨![1, g], by simp⟩
      left_inv k := by
        ext i
        fin_cases i
        · exact (k.2 0 rfl).symm
        · rfl
      right_inv _ := rfl }

variable [TopologicalSpace X] {B : Set X} {C : Set (PathTransport X G)}
  (hC : ∀ τ ∈ C, ∀ k ∈ relativeGaugeGroup G B, τ.gauge k ∈ C)

/-- The transport of a path is multiplied by the values of the gauge transformation at its ends. -/
theorem gaugeAction_smul_toFun (k : relativeGaugeGroup G B) (τ : C) {x y : X} (γ : Path x y) :
    letI := gaugeAction B C hC
    (k • τ).1.toFun γ = k.1 x * τ.1.toFun γ * (k.1 y)⁻¹ := by
  change ((k.1 x)⁻¹)⁻¹ * τ.1.toFun γ * (k.1 y)⁻¹ = _
  rw [inv_inv]

/-- The orbits are the gauge classes relative to `B`. -/
theorem orbitRel_gaugeAction :
    letI := gaugeAction B C hC
    MulAction.orbitRel (relativeGaugeGroup G B) C = gaugeSetoid B C := by
  let _ := gaugeAction B C hC
  refine Setoid.ext fun τ τ' => ?_
  rw [MulAction.orbitRel_apply]
  constructor
  · rintro ⟨k, rfl⟩
    refine ⟨k.1, k.2, ((τ'.1.gauge_gauge (k⁻¹).1 k.1).trans ?_).symm⟩
    exact (congrArg τ'.1.gauge (funext fun x => inv_mul_cancel (k.1 x))).trans τ'.1.gauge_one
  · rintro ⟨k, hk, h⟩
    refine ⟨⟨k, hk⟩, Subtype.ext ((congrArg (PathTransport.gauge · k⁻¹) h).trans ?_)⟩
    refine (τ.1.gauge_gauge k k⁻¹).trans ?_
    exact (congrArg τ.1.gauge (funext fun x => mul_inv_cancel (k x))).trans τ.1.gauge_one

/-- **The based gauge group acts freely**: on a path-connected space a gauge transformation that is
`1` at a point and fixes a path transport is `1` everywhere. -/
theorem eq_one_of_smul_eq [PathConnectedSpace X] (hB : B.Nonempty) (k : relativeGaugeGroup G B)
    (τ : C) (h : letI := gaugeAction B C hC; k • τ = τ) : k = 1 := by
  obtain ⟨b, hb⟩ := hB
  ext x
  have h₁ := gaugeAction_smul_toFun hC k τ (PathConnectedSpace.somePath b x)
  rw [h, k.2 b hb, one_mul] at h₁
  simpa using h₁

/-! ### Fields with a given restriction -/

/-- The path transports that agree with `σ` on the paths in `B`.  For a manifold with the boundary
`B` they are the fields with a given restriction to the boundary. -/
def fieldsOver (B : Set X) (σ : PathTransport X G) : Set (PathTransport X G) :=
  {τ | ∀ ⦃x y : X⦄ (γ : Path x y), (∀ t, γ t ∈ B) → τ.toFun γ = σ.toFun γ}

/-- The relative gauge group preserves the fields with a given restriction. -/
theorem gauge_mem_fieldsOver (B : Set X) (σ : PathTransport X G) :
    ∀ τ ∈ fieldsOver B σ, ∀ k ∈ relativeGaugeGroup G B, τ.gauge k ∈ fieldsOver B σ := by
  intro τ hτ k hk x y γ hγ
  have hx : k x = 1 := hk x (γ.source ▸ hγ 0)
  have hy : k y = 1 := hk y (γ.target ▸ hγ 1)
  rw [PathTransport.gauge_toFun, hx, hy, inv_one, one_mul, mul_one, hτ γ hγ]

/-- It acts freely on them, when the space is path-connected and `B` is not empty. -/
theorem eq_one_of_smul_eq_fieldsOver [PathConnectedSpace X] (hB : B.Nonempty)
    (σ : PathTransport X G) (k : relativeGaugeGroup G B) (τ : fieldsOver B σ)
    (h : letI := gaugeAction B _ (gauge_mem_fieldsOver B σ); k • τ = τ) : k = 1 :=
  eq_one_of_smul_eq _ hB k τ h

/-- On the line with the points `0` and `1` fixed there is one orbit for every element of the group:
the transport from `0` to `1` determines the field up to gauge transformations. -/
theorem natCard_orbits_line (σ : PathTransport ℝ G) :
    letI := gaugeAction {0, 1} _ (gauge_mem_fieldsOver {0, 1} σ)
    Nat.card (MulAction.orbitRel.Quotient (relativeGaugeGroup G ({0, 1} : Set ℝ))
      (fieldsOver {0, 1} σ)) = Nat.card G := by
  classical
  let _ := gaugeAction {0, 1} _ (gauge_mem_fieldsOver {0, 1} σ)
  have hom {x y : ℝ} (γ γ' : Path x y) (τ : PathTransport ℝ G) : τ.toFun γ = τ.toFun γ' :=
    τ.map_homotopic (SimplyConnectedSpace.paths_homotopic γ γ')
  let p (x y : ℝ) : Path x y := PathConnectedSpace.somePath x y
  have hp (τ : PathTransport ℝ G) (x y : ℝ) : τ.toFun (p 0 x) * τ.toFun (p x y) = τ.toFun (p 0 y) :=
    (τ.map_trans _ _).symm.trans (hom _ _ τ)
  have hp0 (τ : PathTransport ℝ G) : τ.toFun (p 0 0) = 1 := mul_eq_left.1 (hp τ 0 0)
  let f : MulAction.orbitRel.Quotient (relativeGaugeGroup G ({0, 1} : Set ℝ))
      (fieldsOver {0, 1} σ) → G := Quotient.lift (fun τ => τ.1.toFun (p 0 1)) <| by
    rintro _ τ ⟨k, rfl⟩
    refine (gaugeAction_smul_toFun _ k τ _).trans ?_
    rw [k.2 0 (by simp), k.2 1 (by simp), inv_one, one_mul, mul_one]
  refine Nat.card_congr (Equiv.ofBijective f ⟨?_, fun g => ?_⟩)
  · rintro ⟨τ⟩ ⟨τ'⟩ (h : τ.1.toFun (p 0 1) = τ'.1.toFun (p 0 1))
    refine Quotient.sound ⟨⟨fun x => (τ.1.toFun (p 0 x))⁻¹ * τ'.1.toFun (p 0 x), ?_⟩,
      Subtype.ext (PathTransport.ext' fun {x y} γ => ?_)⟩
    · rintro x (rfl | rfl)
      · simp [hp0]
      · simp [h]
    · have h1 (τ : PathTransport ℝ G) : τ.toFun γ = (τ.toFun (p 0 x))⁻¹ * τ.toFun (p 0 y) := by
        rw [← hp τ x y, inv_mul_cancel_left]
        exact hom _ _ τ
      refine (gaugeAction_smul_toFun _ _ τ' γ).trans ?_
      rw [h1 τ.1, h1 τ'.1]
      change (τ.1.toFun (p 0 x))⁻¹ * τ'.1.toFun (p 0 x) * _ *
        ((τ.1.toFun (p 0 y))⁻¹ * τ'.1.toFun (p 0 y))⁻¹ = _
      group
  · let h (x : ℝ) : G := if x = 1 then (σ.toFun (p 0 1))⁻¹ * g else 1
    refine ⟨Quotient.mk _ ⟨σ.gauge h, fun x y γ hγ => ?_⟩, ?_⟩
    · obtain rfl : x = y := (Set.toFinite {(0 : ℝ), 1}).countable.isTotallyDisconnected _
        (Set.range_subset_iff.2 hγ) (isPreconnected_range γ.continuous) ⟨0, γ.source⟩ ⟨1, γ.target⟩
      rw [PathTransport.gauge_toFun, hom γ (Path.refl x), σ.map_refl, mul_one, inv_mul_cancel]
    · change (σ.gauge h).toFun (p 0 1) = g
      simp [PathTransport.gauge_toFun, h]

end Published2.GaugeGroupTest
