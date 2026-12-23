/-
Tests for positive domains.
-/
import Canon.FloerAnalysis.MultiDiagram
import Canon.Published3.HeegaardDiagram.TwoChain
import Canon.Published3.HeegaardFloer.PositiveDomain
import Mathlib.Tactic

/-!
# Tests for `Published3.IsPositiveDomain`

* For two families of circles the positive domains are the 2-chains without negative coefficients.
* A multi-diagram is admissible exactly when no positive multi-periodic domain but zero exists.
* In the plane cut along the unit circle the disc is a positive domain.  The disc with multiplicity
  `-1` is none, and half of the disc is no domain.
* Sums of positive domains are positive, more circles keep a positive domain, and the values on the
  circles do not matter.
-/

namespace Published3

namespace PositiveDomainTest

open FloerAnalysis HeegaardDiagram Set

variable {S : Type*} [TopologicalSpace S] {C C' : Set S} {φ ψ : S → ℤ}

/-- The values on the circles do not matter. -/
theorem isPositiveDomain_congr (h : ∀ x ∉ C, φ x = ψ x) :
    IsPositiveDomain C φ ↔ IsPositiveDomain C ψ := by
  refine forall₂_congr fun x hx => ?_
  rw [h x hx]
  refine and_congr_right fun _ => forall₂_congr fun y hy => ?_
  rw [h y (connectedComponentIn_subset _ _ hy)]

/-- Positive domains can be added. -/
theorem isPositiveDomain_add (hφ : IsPositiveDomain C φ) (hψ : IsPositiveDomain C ψ) :
    IsPositiveDomain C (φ + ψ) := fun x hx =>
  ⟨add_nonneg (hφ x hx).1 (hψ x hx).1, fun y hy =>
    congrArg₂ (· + ·) ((hφ x hx).2 y hy) ((hψ x hx).2 y hy)⟩

/-- A positive domain stays one when further circles are drawn. -/
theorem isPositiveDomain_mono (h : C ⊆ C') (hφ : IsPositiveDomain C φ) : IsPositiveDomain C' φ :=
  fun x hx => ⟨(hφ x (notMem_subset h hx)).1, fun y hy =>
    (hφ x (notMem_subset h hx)).2 y (connectedComponentIn_mono x (compl_subset_compl.2 h) hy)⟩

/-- A constant function is a domain, and it is positive when its value is not negative. -/
theorem isPositiveDomain_const (hC : C ≠ univ) (m : ℤ) :
    IsPositiveDomain C (fun _ => m) ↔ 0 ≤ m := by
  obtain ⟨x, hx⟩ := (ne_univ_iff_exists_notMem C).1 hC
  exact ⟨fun h => (h x hx).1, fun h _ _ => ⟨h, fun _ _ => rfl⟩⟩

/-- Without circles a point is one region, and the sign of its multiplicity decides. -/
theorem isPositiveDomain_point : IsPositiveDomain (∅ : Set Unit) (fun _ => 1) ∧
    ¬ IsPositiveDomain (∅ : Set Unit) (fun _ => -1) := by
  simp [IsPositiveDomain]

/-! ### Two families of circles -/

variable {d : ℕ} {a b : Fin d → Set S}

/-- A 2-chain of a Heegaard diagram is a positive domain when it has no negative coefficient. -/
theorem isPositiveDomain_multiplicity (φ : TwoChain a b) :
    IsPositiveDomain (curveUnion a ∪ curveUnion b) φ.multiplicity ↔ 0 ≤ φ := by
  constructor
  · rintro h ⟨_, x, hx, rfl⟩
    have h1 := (h x hx).1
    rwa [TwoChain.multiplicity, dif_pos hx] at h1
  · intro h x hx
    have hx' : x ∈ offCurves a b := hx
    refine ⟨by rw [TwoChain.multiplicity, dif_pos hx']; exact h _, fun y hy => ?_⟩
    have hy' : y ∈ offCurves a b := connectedComponentIn_subset _ _ hy
    rw [TwoChain.multiplicity, TwoChain.multiplicity, dif_pos hx', dif_pos hy']
    congr 2
    exact (connectedComponentIn_eq hy).symm

/-- When there are finitely many regions, every positive domain comes from a 2-chain. -/
theorem exists_twoChain [Finite (Region a b)]
    (h : IsPositiveDomain (curveUnion a ∪ curveUnion b) φ) :
    ∃ ψ : TwoChain a b, 0 ≤ ψ ∧ ∀ p ∉ curveUnion a ∪ curveUnion b, ψ.multiplicity p = φ p := by
  let ψ : TwoChain a b := Finsupp.equivFunOnFinite.symm fun R => φ R.2.choose
  have hψ : ∀ p ∉ curveUnion a ∪ curveUnion b, ψ.multiplicity p = φ p := by
    intro p hp
    have hp' : p ∈ offCurves a b := hp
    rw [TwoChain.multiplicity, dif_pos hp']
    obtain ⟨hq, hpq⟩ :=
      (mem_image_of_mem (connectedComponentIn (offCurves a b)) hp').choose_spec
    have hmem := mem_connectedComponentIn hq
    rw [hpq] at hmem
    exact (h p hp).2 _ hmem
  exact ⟨ψ, (isPositiveDomain_multiplicity ψ).1 ((isPositiveDomain_congr hψ).2 h), hψ⟩

/-! ### Multi-diagrams -/

/-- The points on the circles of a multi-diagram. -/
abbrev circles {n : ℕ} (D : MultiDiagram n) : Set D.Surface :=
  ⋃ i, ⋃ c, range (D.curve i c)

/-- A multi-diagram is admissible when zero is its only positive multi-periodic domain. -/
theorem isAdmissible_iff {n : ℕ} (D : MultiDiagram n) :
    D.IsAdmissible ↔ ∀ φ, D.IsMultiPeriodicDomain φ → IsPositiveDomain (circles D) φ →
      ∀ p ∉ circles D, φ p = 0 := by
  have hneg : ∀ φ, D.IsMultiPeriodicDomain φ → D.IsMultiPeriodicDomain (-φ) := by
    intro φ h i
    refine ⟨fun x hx y hy => congrArg Neg.neg ((h i).1 x hx y hy), fun y hy => ?_,
      fun p hp c hc q hq => ?_⟩
    · rw [Pi.neg_apply, (h i).2.1 y hy, neg_zero]
    · simpa only [Pi.neg_apply, mul_neg, Finset.sum_neg_distrib, neg_eq_zero] using
        (h i).2.2 p hp c hc q hq
  have hpos : ∀ φ, D.IsMultiPeriodicDomain φ → (∀ p ∉ circles D, 0 ≤ φ p) →
      IsPositiveDomain (circles D) φ := by
    intro φ h h0 x hx
    refine ⟨h0 x hx, ?_⟩
    have hn : 0 < n := by have := D.two_le; omega
    have hC : univ \ ((⋃ c, range (D.curve ⟨0, hn⟩ c)) ∪
        ⋃ j ∈ {j | j ≠ (⟨0, hn⟩ : Fin n)}, ⋃ c, range (D.curve j c)) = (circles D)ᶜ := by
      rw [← compl_eq_univ_sdiff, compl_inj_iff]
      ext p
      simp only [mem_union, mem_iUnion, mem_ofPred_eq, exists_prop]
      constructor
      · rintro (hp | ⟨j, -, hp⟩)
        exacts [⟨_, hp⟩, ⟨j, hp⟩]
      · rintro ⟨j, hp⟩
        by_cases hj : j = ⟨0, hn⟩
        exacts [Or.inl (hj ▸ hp), Or.inr ⟨j, hj, hp⟩]
    have h1 := (h ⟨0, hn⟩).1
    rw [hC] at h1
    exact h1 x hx
  constructor
  · intro h φ hφ hp p hpC
    by_contra h0
    obtain ⟨q, hq, hlt⟩ := (h φ hφ ⟨p, hpC, h0⟩).2
    exact absurd (hp q hq).1 (not_le.2 hlt)
  · rintro h φ hφ ⟨p, hp, h0⟩
    constructor
    · by_contra! h1
      refine h0 (neg_eq_zero.1 (h (-φ) (hneg φ hφ) (hpos _ (hneg φ hφ) fun q hq => ?_) p hp))
      exact neg_nonneg.2 (h1 q hq)
    · by_contra! h1
      exact h0 (h φ hφ (hpos φ hφ h1) p hp)

/-! ### The plane cut along a circle -/

/-- The disc with multiplicity one. -/
theorem isPositiveDomain_disc :
    IsPositiveDomain (Metric.sphere (0 : ℂ) 1) fun z => if ‖z‖ < 1 then 1 else 0 := by
  intro x hx
  refine ⟨by beta_reduce; split_ifs <;> norm_num, fun y hy => ?_⟩
  have hc := (isPreconnected_connectedComponentIn (F := (Metric.sphere (0 : ℂ) 1)ᶜ) (x := x)).image
    norm continuous_norm.continuousOn
  have h1 : (1 : ℝ) ∉ norm '' connectedComponentIn (Metric.sphere (0 : ℂ) 1)ᶜ x := by
    rintro ⟨z, hz, h⟩
    exact connectedComponentIn_subset _ _ hz (by simpa using h)
  have hxm := mem_image_of_mem norm (mem_connectedComponentIn (F := (Metric.sphere (0 : ℂ) 1)ᶜ) hx)
  have hym := mem_image_of_mem norm hy
  have key : ‖y‖ < 1 ↔ ‖x‖ < 1 := by
    constructor
    · intro h
      by_contra! h'
      exact h1 (hc.ordConnected.out hym hxm ⟨h.le, h'⟩)
    · intro h
      by_contra! h'
      exact h1 (hc.ordConnected.out hxm hym ⟨h.le, h'⟩)
  simp only [key]

/-- A negative value on the circle does no harm. -/
theorem isPositiveDomain_circle :
    IsPositiveDomain (Metric.sphere (0 : ℂ) 1) fun z => if ‖z‖ = 1 then -1 else 0 := by
  refine (isPositiveDomain_congr (ψ := fun _ => 0) fun x hx => if_neg ?_).2 fun _ _ =>
    ⟨le_rfl, fun _ _ => rfl⟩
  rwa [mem_sphere_zero_iff_norm] at hx

/-- With multiplicity `-1` the disc is no positive domain. -/
theorem not_isPositiveDomain_neg_disc :
    ¬ IsPositiveDomain (Metric.sphere (0 : ℂ) 1) fun z => if ‖z‖ < 1 then -1 else 0 := fun h => by
  have h1 := (h 0 (by simp)).1
  norm_num at h1

/-- Half of the disc is no domain. -/
theorem not_isPositiveDomain_half :
    ¬ IsPositiveDomain (Metric.sphere (0 : ℂ) 1) fun z => if 0 < z.re then 1 else 0 := fun h => by
  have h1 : Metric.ball (0 : ℂ) 1 ⊆ connectedComponentIn (Metric.sphere (0 : ℂ) 1)ᶜ 0 :=
    (convex_ball _ _).isPreconnected.subset_connectedComponentIn (by simp) fun z hz hz' => by
      rw [mem_ball_zero_iff] at hz
      rw [mem_sphere_zero_iff_norm] at hz'
      exact hz.ne hz'
  have h2 := (h 0 (by simp)).2 (1 / 2 : ℝ) (h1 (by
    rw [mem_ball_zero_iff, Complex.norm_real]
    norm_num))
  norm_num at h2

end PositiveDomainTest

end Published3
