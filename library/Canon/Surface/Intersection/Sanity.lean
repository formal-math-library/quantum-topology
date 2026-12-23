/-
Tests for the geometric intersection number.
-/
import Canon.Surface.Intersection
import Canon.Surface.Curve
import Canon.Lemmas.Surface.Intersection
import Canon.Lemmas.Surface.IntersectionValues
import Canon.Lemmas.Surface.IntersectionTorus
import Canon.Lemmas.Surface.PuncturedDisc
import Mathlib.Order.Interval.Set.Infinite

/-!
# Tests for `Surface.geometricIntersection`

Isotopy with compact support is an equivalence relation, finer than ambient isotopy and equal
to it on compact spaces; the integers and the half-integers of the line tell the two apart,
concentric circles of the plane are isotopic with compact support, and a set isotopic to a
simple closed curve is a simple closed curve.

The geometric intersection number is a minimum, may be computed by moving one set only, is
symmetric, invariant under isotopies with compact support and under homeomorphisms, bounded by
the number of common points, and zero for disjoint sets.
Its values: `0` for the meridian of the torus with itself and for the unit circle of the plane
or of the punctured plane with itself, `1` for the meridian and the longitude of the torus,
`|p * s - q * r|` for the curves of coprime slopes `(p, q)` and `(r, s)` of the torus, for
instance `2` for the meridian and the curve `w = z ^ 2`, `1` for the core of an annulus and an arc
from end to end, `1` for such an arc and one that winds once around the annulus, and `⊤` for the
integers of the line with themselves.
-/

namespace Surface.IntersectionSanity

open Set Metric Topology

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-! ### Isotopy with compact support -/

/-- Every set is isotopic to itself. -/
theorem isotopicWithCompactSupport_refl (K : Set X) : IsotopicWithCompactSupport K K :=
  IsotopicWithCompactSupport.refl K

/-- Isotopy with compact support is symmetric. -/
theorem isotopicWithCompactSupport_symm {K K' : Set X} (h : IsotopicWithCompactSupport K K') :
    IsotopicWithCompactSupport K' K :=
  h.symm

/-- Isotopy with compact support is transitive. -/
theorem isotopicWithCompactSupport_trans {K K' K'' : Set X}
    (h : IsotopicWithCompactSupport K K') (h' : IsotopicWithCompactSupport K' K'') :
    IsotopicWithCompactSupport K K'' :=
  h.trans h'

/-- Sets isotopic with compact support are ambient isotopic. -/
theorem ambientIsotopic_of_isotopicWithCompactSupport {K K' : Set X}
    (h : IsotopicWithCompactSupport K K') : Knot.AmbientIsotopic K K' :=
  h.ambientIsotopic

/-- On a compact space, isotopy with compact support is ambient isotopy. -/
theorem isotopicWithCompactSupport_iff_ambientIsotopic [CompactSpace X] {K K' : Set X} :
    IsotopicWithCompactSupport K K' ↔ Knot.AmbientIsotopic K K' :=
  IsotopicWithCompactSupport.iff_ambientIsotopic

/-- In the plane the circles of radius `1` and `2` about the origin are isotopic with compact
support: push radially inside the disc of radius `3`. -/
theorem isotopicWithCompactSupport_concentric_circles :
    IsotopicWithCompactSupport (sphere (0 : ℂ) 1) (sphere (0 : ℂ) 2) := by
  obtain ⟨h, hc, h0, -, hb, -, -, h1⟩ := RadialIsotopy.exists_radial_isotopy (0 : ℂ)
    (a := 1 / 2) (r := 1) (r' := 2) (b := 3) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)
  refine ⟨h, hc, h0, ⟨closedBall 0 3, isCompact_closedBall 0 3, fun t x hx => hb t x ?_⟩, h1⟩
  rw [mem_closedBall_zero_iff, not_le] at hx
  rw [sub_zero]
  exact hx.le

/-- The integers and the half-integers of the real line are ambient isotopic: translate. -/
theorem ambientIsotopic_int_shift :
    Knot.AmbientIsotopic (range ((↑) : ℤ → ℝ))
      ((fun x : ℝ => x + 1 / 2) '' range ((↑) : ℤ → ℝ)) := by
  refine ⟨fun t => Homeomorph.addRight ((t : ℝ) * (1 / 2)), ?_, ?_, ?_⟩
  · have : Continuous fun p : unitInterval × ℝ => p.2 + (p.1 : ℝ) * (1 / 2) := by fun_prop
    exact this
  · ext x
    simp
  · ext x
    simp

/-- A homeomorphism of the real line which is the identity outside a compact set fixes all
large integers. -/
theorem exists_forall_int_fixed {h : unitInterval → ℝ ≃ₜ ℝ}
    (hS : ∃ S : Set ℝ, IsCompact S ∧ ∀ t, ∀ x ∉ S, h t x = x) :
    ∃ N : ℤ, ∀ n : ℤ, N < n → h 1 (n : ℝ) = n := by
  obtain ⟨S, hSc, hfix⟩ := hS
  obtain ⟨R, hR⟩ := hSc.isBounded.exists_norm_le
  refine ⟨⌈R⌉, fun n hn => hfix 1 _ fun hmem => ?_⟩
  have h1 : ‖(n : ℝ)‖ ≤ R := hR _ hmem
  have h2 : R < (n : ℝ) := by
    have := Int.le_ceil R
    have h3 : ((⌈R⌉ : ℤ) : ℝ) < (n : ℝ) := by exact_mod_cast hn
    linarith
  have h3 : (n : ℝ) ≤ ‖(n : ℝ)‖ := le_abs_self _
  linarith

/-- The integers and the half-integers of the real line are not isotopic with compact
support: an isotopy with compact support fixes all large integers. -/
theorem not_isotopicWithCompactSupport_int_shift :
    ¬ IsotopicWithCompactSupport (range ((↑) : ℤ → ℝ))
      ((fun x : ℝ => x + 1 / 2) '' range ((↑) : ℤ → ℝ)) := by
  rintro ⟨h, -, -, hS, h1⟩
  obtain ⟨N, hN⟩ := exists_forall_int_fixed hS
  have hmem : ((N + 1 : ℤ) : ℝ) ∈ h 1 '' range ((↑) : ℤ → ℝ) :=
    ⟨((N + 1 : ℤ) : ℝ), ⟨N + 1, rfl⟩, hN (N + 1) (by omega)⟩
  rw [h1] at hmem
  obtain ⟨x, ⟨m, rfl⟩, hm⟩ := hmem
  have h2 : (2 : ℝ) * m + 1 = 2 * (N + 1 : ℤ) := by
    have : ((m : ℝ) + 1 / 2) = ((N + 1 : ℤ) : ℝ) := hm
    linarith
  have h3 : (2 : ℤ) * m + 1 = 2 * (N + 1) := by exact_mod_cast h2
  omega

/-- A set isotopic to a simple closed curve is a simple closed curve: the sets over which the
infimum is taken are curves of the same kind as the given ones. -/
theorem isSimpleClosedCurve_of_isotopicWithCompactSupport {C C' : Set X}
    (h : IsotopicWithCompactSupport C C') (hC : IsSimpleClosedCurve C) :
    IsSimpleClosedCurve C' := by
  obtain ⟨f, rfl⟩ := h.exists_homeomorph
  obtain ⟨γ, hγ, rfl⟩ := hC
  exact ⟨f ∘ γ, f.isEmbedding.comp hγ, by rw [range_comp]⟩

/-! ### Properties of the intersection number -/

/-- The infimum is a minimum: some pair of isotopic copies meets in exactly `i(α, β)` points. -/
theorem exists_encard_inter_eq_geometricIntersection (α β : Set X) :
    ∃ α' β', IsotopicWithCompactSupport α α' ∧ IsotopicWithCompactSupport β β' ∧
      (α' ∩ β').encard = geometricIntersection α β := by
  by_cases hn : geometricIntersection α β = ⊤
  · refine ⟨α, β, IsotopicWithCompactSupport.refl α, IsotopicWithCompactSupport.refl β, ?_⟩
    have h := geometricIntersection_le_encard_inter_self α β
    rw [hn, top_le_iff] at h
    rw [h, hn]
  · by_contra hne
    have hlt : ∀ α' β', IsotopicWithCompactSupport α α' → IsotopicWithCompactSupport β β' →
        geometricIntersection α β + 1 ≤ (α' ∩ β').encard := by
      intro α' β' hα hβ
      rw [ENat.add_one_le_iff hn]
      refine lt_of_le_of_ne (Surface.geometricIntersection_le_encard_inter hα hβ) fun heq => ?_
      exact hne ⟨α', β', hα, hβ, heq.symm⟩
    have h := le_geometricIntersection hlt
    rw [ENat.add_one_le_iff hn] at h
    exact lt_irrefl _ h

/-- It is enough to move one of the two sets: the intersection number is the least number of
points in which an isotopic copy of the first set meets the second set itself. -/
theorem geometricIntersection_eq_iInf_left (α β : Set X) :
    geometricIntersection α β =
      ⨅ (α' : Set X) (_ : IsotopicWithCompactSupport α α'), (α' ∩ β).encard := by
  apply le_antisymm
  · exact le_iInf fun α' => le_iInf fun hα =>
      Surface.geometricIntersection_le_encard_inter hα (IsotopicWithCompactSupport.refl β)
  · refine le_geometricIntersection fun α' β' hα hβ => ?_
    obtain ⟨k, kc, k0, kS, rfl⟩ := hβ
    have hback : k 1 '' ((k 1).symm '' α') = α' := by
      rw [← image_comp]
      simp
    have hL : IsotopicWithCompactSupport ((k 1).symm '' α') α' := ⟨k, kc, k0, kS, hback⟩
    have himg : k 1 '' ((k 1).symm '' α' ∩ β) = α' ∩ k 1 '' β := by
      rw [image_inter (k 1).injective, hback]
    have hle : (⨅ (α'' : Set X) (_ : IsotopicWithCompactSupport α α''), (α'' ∩ β).encard) ≤
        ((k 1).symm '' α' ∩ β).encard :=
      iInf_le_of_le ((k 1).symm '' α') (iInf_le _ (hα.trans hL.symm))
    rw [← himg, (k 1).injective.encard_image]
    exact hle

/-- The intersection number is symmetric. -/
theorem geometricIntersection_comm (α β : Set X) :
    geometricIntersection α β = geometricIntersection β α :=
  Surface.geometricIntersection_comm α β

/-- The intersection number is at most the number of common points. -/
theorem geometricIntersection_le_encard_inter (α β : Set X) :
    geometricIntersection α β ≤ (α ∩ β).encard :=
  geometricIntersection_le_encard_inter_self α β

/-- Two sets that meet in finitely many points have a finite intersection number. -/
theorem geometricIntersection_ne_top {α β : Set X} (h : (α ∩ β).Finite) :
    geometricIntersection α β ≠ ⊤ :=
  ne_top_of_le_ne_top (encard_ne_top_iff.2 h) (geometricIntersection_le_encard_inter_self α β)

/-- Disjoint sets have intersection number zero. -/
theorem geometricIntersection_eq_zero_of_disjoint {α β : Set X} (h : Disjoint α β) :
    geometricIntersection α β = 0 :=
  geometricIntersection_eq_zero_of_disjoint_self h

/-- The intersection number does not change when the first set is moved by an isotopy with
compact support. -/
theorem geometricIntersection_congr_left {α α' : Set X} (h : IsotopicWithCompactSupport α α')
    (β : Set X) : geometricIntersection α β = geometricIntersection α' β :=
  Surface.geometricIntersection_congr_left h β

/-- The intersection number does not change when the second set is moved by an isotopy with
compact support. -/
theorem geometricIntersection_congr_right (α : Set X) {β β' : Set X}
    (h : IsotopicWithCompactSupport β β') :
    geometricIntersection α β = geometricIntersection α β' :=
  Surface.geometricIntersection_congr_right α h

/-- A homeomorphism of the ambient spaces preserves intersection numbers. -/
theorem geometricIntersection_image_homeomorph (e : X ≃ₜ Y) (α β : Set X) :
    geometricIntersection (e '' α) (e '' β) = geometricIntersection α β :=
  geometricIntersection_image e α β

/-- On a compact space the intersection number is the least number of common points of ambient
isotopic copies of the two sets. -/
theorem geometricIntersection_eq_iInf_ambientIsotopic [CompactSpace X] (α β : Set X) :
    geometricIntersection α β =
      ⨅ (α' : Set X) (β' : Set X) (_ : Knot.AmbientIsotopic α α')
        (_ : Knot.AmbientIsotopic β β'), (α' ∩ β').encard :=
  Surface.geometricIntersection_eq_iInf_ambientIsotopic α β

/-! ### Values -/

/-- On the torus the meridian has intersection number `0` with itself: a rotation pushes it to
a parallel copy. -/
theorem geometricIntersection_torus_meridian_self :
    geometricIntersection {p : Circle × Circle | p.2 = 1} {p : Circle × Circle | p.2 = 1} = 0 :=
  Surface.geometricIntersection_torus_meridian_self

/-- On the torus the meridian and the longitude have intersection number `1`. -/
theorem geometricIntersection_torus_meridian_longitude :
    geometricIntersection {p : Circle × Circle | p.2 = 1} {p : Circle × Circle | p.1 = 1} = 1 :=
  Surface.geometricIntersection_torus_meridian_longitude

/-- On the torus the curves of coprime slopes `(p, q)` and `(r, s)` have intersection number
`|p * s - q * r|`: the straight curves meet in that many points and no isotopies do better. -/
theorem geometricIntersection_torus_slope {p q r s : ℤ} (hpq : IsCoprime p q)
    (hrs : IsCoprime r s) :
    geometricIntersection (range fun z : Circle => (z ^ p, z ^ q))
      (range fun z : Circle => (z ^ r, z ^ s)) = (p * s - q * r).natAbs :=
  Surface.geometricIntersection_torus_slope hpq hrs

/-- On the torus the meridian `{w = 1}` and the curve `{w = z ^ 2}`, which winds twice around
the second factor, have intersection number `2`. -/
theorem geometricIntersection_torus_meridian_double :
    geometricIntersection {p : Circle × Circle | p.2 = 1}
      {p : Circle × Circle | p.2 = p.1 ^ 2} = 2 := by
  have h1 : {p : Circle × Circle | p.2 = 1} =
      range fun z : Circle => (z ^ (1 : ℤ), z ^ (0 : ℤ)) := by
    ext p
    constructor
    · intro hp
      exact ⟨p.1, Prod.ext (by simp) (by simpa using (show p.2 = 1 from hp).symm)⟩
    · rintro ⟨z, rfl⟩
      simp
  have h2 : {p : Circle × Circle | p.2 = p.1 ^ 2} =
      range fun z : Circle => (z ^ (1 : ℤ), z ^ (2 : ℤ)) := by
    ext p
    constructor
    · intro hp
      refine ⟨p.1, Prod.ext (by simp) ?_⟩
      have hp' : p.2 = p.1 ^ 2 := hp
      rw [hp']
      exact zpow_natCast p.1 2
    · rintro ⟨z, rfl⟩
      show z ^ (2 : ℤ) = (z ^ (1 : ℤ)) ^ 2
      rw [zpow_one]
      exact zpow_natCast z 2
  rw [h1, h2, Surface.geometricIntersection_torus_slope isCoprime_one_left isCoprime_one_left]
  rfl

/-- In the plane the unit circle has intersection number `0` with itself. -/
theorem geometricIntersection_unit_circle_self :
    geometricIntersection (sphere (0 : ℂ) 1) (sphere (0 : ℂ) 1) = 0 :=
  geometricIntersection_complex_eq_zero (isCompact_sphere 0 1) (isCompact_sphere 0 1)

/-- In the real line the set of integers has infinite intersection number with itself: two
copies moved by isotopies with compact support still share all large integers. -/
theorem geometricIntersection_int_int :
    geometricIntersection (range ((↑) : ℤ → ℝ)) (range ((↑) : ℤ → ℝ)) = ⊤ := by
  refine le_antisymm le_top (le_iInf fun α' => le_iInf fun β' => le_iInf fun hα =>
    le_iInf fun hβ => ?_)
  obtain ⟨h, -, -, hS, h1⟩ := hα
  obtain ⟨k, -, -, kS, k1⟩ := hβ
  obtain ⟨N, hN⟩ := exists_forall_int_fixed hS
  obtain ⟨M, hM⟩ := exists_forall_int_fixed kS
  rw [top_le_iff, encard_eq_top_iff]
  have hinf : ((fun n : ℤ => (n : ℝ)) '' Ioi (max N M)).Infinite :=
    (Ioi_infinite _).image Int.cast_injective.injOn
  refine hinf.mono ?_
  rintro x ⟨n, hn, rfl⟩
  have hn' : max N M < n := hn
  constructor
  · rw [← h1]
    exact ⟨(n : ℝ), ⟨n, rfl⟩, hN n (lt_of_le_of_lt (le_max_left _ _) hn')⟩
  · rw [← k1]
    exact ⟨(n : ℝ), ⟨n, rfl⟩, hM n (lt_of_le_of_lt (le_max_right _ _) hn')⟩

/-- An isotopy of the annulus `Circle × ℝ` with compact support fixes all points far out on both
sides. -/
theorem exists_forall_annulus_fixed {h : unitInterval → Circle × ℝ ≃ₜ Circle × ℝ}
    (hS : ∃ S : Set (Circle × ℝ), IsCompact S ∧ ∀ t, ∀ x ∉ S, h t x = x) :
    ∃ R : ℝ, 1 < R ∧ ∀ t z s, R ≤ |s| → h t (z, s) = (z, s) := by
  obtain ⟨S, hS, hfix⟩ := hS
  obtain ⟨R, hR⟩ := (hS.image continuous_snd).isBounded.exists_norm_le
  refine ⟨max R 1 + 1, by linarith [le_max_right R 1], fun t z s hs => hfix t _ fun hmem => ?_⟩
  have h1 : |s| ≤ R := hR s ⟨_, hmem, rfl⟩
  linarith [le_max_left R 1]

/-- In the annulus `Circle × ℝ`, the sphere without two points, an arc from one puncture to the
other and the core have intersection number `1`. -/
theorem geometricIntersection_annulus_arc_core :
    geometricIntersection {p : Circle × ℝ | p.1 = 1} {p : Circle × ℝ | p.2 = 0} = 1 := by
  apply le_antisymm
  · refine (geometricIntersection_le_encard_inter_self _ _).trans ?_
    have h : {p : Circle × ℝ | p.1 = 1} ∩ {p : Circle × ℝ | p.2 = 0} = {(1, 0)} := by
      ext p
      exact ⟨fun ⟨h1, h2⟩ => Prod.ext h1 h2, by rintro rfl; exact ⟨rfl, rfl⟩⟩
    rw [h, encard_singleton]
  · rw [geometricIntersection_eq_iInf_left]
    refine le_iInf fun α' => le_iInf fun hα => one_le_encard_iff_nonempty.2 ?_
    obtain ⟨h, -, -, hS, rfl⟩ := hα
    obtain ⟨R, hR, hfix⟩ := exists_forall_annulus_fixed hS
    have hc : Continuous fun s : ℝ => (h 1 (1, s)).2 := by fun_prop
    obtain ⟨s, -, hs⟩ := intermediate_value_Icc (by linarith : -R ≤ R) hc.continuousOn
      (show (0 : ℝ) ∈ _ by
        rw [hfix 1 1 (-R) (by rw [abs_neg]; exact le_abs_self R), hfix 1 1 R (le_abs_self R)]
        constructor <;> simp <;> linarith)
    exact ⟨h 1 (1, s), ⟨(1, s), rfl, rfl⟩, hs⟩

/-- In the annulus an arc from end to end and the arc that winds once around the annulus on its way
have intersection number `1`: an isotopy with compact support does not undo the winding. -/
theorem geometricIntersection_annulus_arc_twist :
    geometricIntersection {p : Circle × ℝ | p.1 = -1}
      {p : Circle × ℝ | p.1 = Circle.exp (2 * Real.pi * max 0 (min p.2 1))} = 1 := by
  have hpi := Real.pi_pos
  have hneg : (-1 : Circle) = Circle.exp Real.pi := Circle.ext (by simp)
  apply le_antisymm
  · refine (geometricIntersection_le_encard_inter_self _ _).trans ?_
    have h : {p : Circle × ℝ | p.1 = -1} ∩
        {p : Circle × ℝ | p.1 = Circle.exp (2 * Real.pi * max 0 (min p.2 1))} ⊆
          {(-1, 1 / 2)} := by
      rintro ⟨z, s⟩ ⟨h1, h2⟩
      obtain rfl : z = -1 := h1
      obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (hneg.symm.trans h2)
      have h4 : (1 : ℝ) = 2 * max 0 (min s 1) + m * 2 := by
        apply mul_left_cancel₀ hpi.ne'
        linarith
      have h5 : (0 : ℝ) ≤ max 0 (min s 1) := le_max_left _ _
      have h6 : max 0 (min s 1) ≤ 1 := max_le zero_le_one (min_le_right _ _)
      have h7 : (m : ℝ) < 1 := by linarith
      have h8 : (-1 : ℝ) < m := by linarith
      have h9 : m = 0 := by
        have : m < 1 := by exact_mod_cast h7
        have : -1 < m := by exact_mod_cast h8
        omega
      rw [h9] at h4
      have h10 : max 0 (min s 1) = 1 / 2 := by push_cast at h4; linarith
      have h11 : s = 1 / 2 := by
        rcases le_total s 1 with hs | hs
        · rw [min_eq_left hs] at h10
          rcases le_total 0 s with hs' | hs'
          · rwa [max_eq_right hs'] at h10
          · rw [max_eq_left hs'] at h10; norm_num at h10
        · rw [min_eq_right hs] at h10; norm_num at h10
      rw [h11]; rfl
    exact (encard_le_encard h).trans (encard_singleton _).le
  · rw [geometricIntersection_eq_iInf_left]
    refine le_iInf fun α' => le_iInf fun hα => one_le_encard_iff_nonempty.2 ?_
    obtain ⟨h, hc, h0, hS, rfl⟩ := hα
    obtain ⟨R, hR, hfix⟩ := exists_forall_annulus_fixed hS
    let g : ℝ × ℝ → Circle × ℝ := fun p => h (projIcc 0 1 zero_le_one p.1) (-1, p.2)
    have hg : Continuous g := by
      have : Continuous fun p : ℝ × ℝ =>
          ((projIcc (0 : ℝ) 1 zero_le_one p.1, ((-1 : Circle), p.2)) :
            unitInterval × (Circle × ℝ)) :=
        (continuous_projIcc.comp continuous_fst).prodMk (continuous_const.prodMk continuous_snd)
      exact hc.comp this
    let K : C(ℝ × ℝ, Circle) :=
      ⟨fun p => (g p).1 * (Circle.exp (2 * Real.pi * max 0 (min (g p).2 1)))⁻¹, by fun_prop⟩
    have hK0 : ∀ s, K (0, s) = Circle.exp (Real.pi - 2 * Real.pi * max 0 (min s 1)) := fun s => by
      have : g (0, s) = (-1, s) := by
        show h (projIcc 0 1 zero_le_one 0) (-1, s) = _
        rw [projIcc_left]
        exact congrArg (fun f : Circle × ℝ ≃ₜ Circle × ℝ => f (-1, s)) h0
      show (g (0, s)).1 * _ = _
      rw [this, hneg, Circle.exp_sub, div_eq_mul_inv]
    obtain ⟨φ, ⟨hφ0, hφ⟩, -⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts K
      (0, 0) Real.pi (by rw [hK0]; simp)
    have hlift : ∀ q, Circle.exp (φ q) = K q := fun q => congr_fun hφ q
    have hstart : ∀ s, φ (0, s) = Real.pi - 2 * Real.pi * max 0 (min s 1) := fun s =>
      congr_fun (Circle.isCoveringMap_exp.eq_of_comp_eq (g₁ := fun s : ℝ => φ (0, s))
        (g₂ := fun s : ℝ => Real.pi - 2 * Real.pi * max 0 (min s 1)) (by fun_prop) (by fun_prop)
        (funext fun s => (hlift _).trans (hK0 s)) 0 (by simp [hφ0])) s
    have hend : ∀ s, R ≤ |s| → φ (1, s) = φ (0, s) := fun s hs =>
      congr_fun (Circle.isCoveringMap_exp.eq_of_comp_eq (g₁ := fun t : ℝ => φ (t, s))
        (g₂ := fun _ : ℝ => φ (0, s)) (by fun_prop) (by fun_prop)
        (funext fun t => by
          have : ∀ t, g (t, s) = (-1, s) := fun t => hfix _ _ _ hs
          simp only [Function.comp_apply, hlift]
          show (g (t, s)).1 * (Circle.exp (2 * Real.pi * max 0 (min (g (t, s)).2 1)))⁻¹ =
            (g (0, s)).1 * (Circle.exp (2 * Real.pi * max 0 (min (g (0, s)).2 1)))⁻¹
          rw [this, this]) 0 rfl) 1
    have hφc : Continuous fun s : ℝ => φ (1, s) := by fun_prop
    obtain ⟨s, -, hs⟩ := intermediate_value_Icc' (by linarith : -R ≤ R) hφc.continuousOn
      (show (0 : ℝ) ∈ _ by
        show 0 ∈ Icc (φ (1, R)) (φ (1, -R))
        rw [hend R (le_abs_self R), hend (-R) (by rw [abs_neg]; exact le_abs_self R), hstart,
          hstart, min_eq_right hR.le, min_eq_left (by linarith : -R ≤ 1),
          max_eq_right zero_le_one, max_eq_left (by linarith : -R ≤ 0)]
        constructor <;> linarith)
    have h1 : K (1, s) = 1 := by
      rw [← hlift]
      show Circle.exp (φ (1, s)) = 1
      rw [show φ (1, s) = 0 from hs, Circle.exp_zero]
    refine ⟨g (1, s), ⟨(-1, s), rfl, ?_⟩, mul_inv_eq_one.1 h1⟩
    show h 1 (-1, s) = h (projIcc 0 1 zero_le_one 1) (-1, s)
    rw [projIcc_right]
    rfl

end Surface.IntersectionSanity
