/-
Tests for the satellite construction and the cable patterns.
-/
import Canon.Published3.Knot.SatelliteConstruction
import Canon.Knot.Cable.Sanity
import Canon.Knot.Peripheral.Sanity
import Canon.Knot.Satellite.Sanity
import Canon.Lemmas.CassonGordon.ZeroSurgery.LiftedKnot
import Canon.Lemmas.Links3.Knot.TorusCurveInSolidTorus

/-!
# Tests for the satellite construction and the cable patterns

The satellite construction.

* The satellite knots `Knot.IsSatellite` are the tame satellites of non-trivial knots with
  essential patterns.
* Values: with the core circle as its pattern a tame knot has itself as its only satellite; with
  the empty pattern the only satellite is empty.
* Properties: the companion of a satellite is tame; a satellite is homeomorphic to its pattern;
  homeomorphisms of the sphere carry satellites to satellites, and a homeomorphism of the solid
  torus that preserves the core may be applied to the pattern.
* Non-examples: a knot and a link of two components are not satellites of each other with the core
  as the pattern; nothing is a satellite of the empty set.

The cable patterns.

* Values: the patterns of the slopes `0 / 1` and `1 / 0` are the longitude and the meridian of the
  concentric torus of radius `1 / 2`; `(-p, -q)` gives the same curve as `(p, q)`; a twist of the
  solid torus adds a multiple of `q` to `p`.
* For coprime `p` and `q` the pattern is a tame simple closed curve, and it is essential, a pattern
  in the sense of `Knot.IsPattern`, exactly when `|q| > 1`.
* The `(p, q)`-cable of a knot along a tube is a satellite of the knot with the cable pattern of
  slope `p / q`; in particular the torus knot `T(p, q)` is such a satellite of the unknot.
-/

namespace Published3

open Knot Set Metric Topology
open scoped Manifold

/-! ### The satellite construction -/

section Construction

variable {M : Type*} [TopologicalSpace M] {P : Set (Circle × closedBall (0 : ℂ) 1)} {C K : Set M}

/-- Value (the core as the pattern). A set is a satellite of `C` with the core circle as the
pattern exactly when it is `C` and `C` has a tube. -/
theorem isSatelliteOf_core_iff :
    IsSatelliteOf {x | (x.2 : ℂ) = 0} C K ↔ K = C ∧ ∃ ν, IsTube C ν := by
  constructor
  · rintro ⟨e, he, rfl⟩
    exact ⟨he.2.1, e, he⟩
  · rintro ⟨rfl, ν, hν⟩
    exact ⟨ν, hν, hν.2.1⟩

/-- Value (the empty pattern). With the empty pattern the only satellite is the empty set. -/
theorem isSatelliteOf_empty_iff : IsSatelliteOf ∅ C K ↔ K = ∅ ∧ ∃ ν, IsTube C ν := by
  constructor
  · rintro ⟨e, he, rfl⟩
    exact ⟨image_empty e, e, he⟩
  · rintro ⟨rfl, ν, hν⟩
    exact ⟨ν, hν, image_empty ν⟩

/-- Non-example. The empty set is the companion of nothing. -/
theorem not_isSatelliteOf_of_empty : ¬ IsSatelliteOf P (∅ : Set M) K := by
  rintro ⟨e, he, -⟩
  exact not_isTube_empty he

/-- Property. A satellite is homeomorphic to its pattern. -/
theorem IsSatelliteOf.nonempty_homeomorph (h : IsSatelliteOf P C K) : Nonempty (P ≃ₜ K) := by
  obtain ⟨e, he, rfl⟩ := h
  exact ⟨he.1.homeomorphImage P⟩

/-- Property. A satellite lies in a closed neighbourhood of its companion: it is the image of a
subset of the solid torus under a tube of the companion. -/
theorem IsSatelliteOf.exists_isTube_subset (h : IsSatelliteOf P C K) :
    ∃ e, IsTube C e ∧ K ⊆ range e := by
  obtain ⟨e, he, rfl⟩ := h
  exact ⟨e, he, image_subset_range e P⟩

/-- Property. A homeomorphism carries a satellite of `C` to a satellite of the image of `C` with
the same pattern. -/
theorem IsSatelliteOf.image {N : Type*} [TopologicalSpace N] (h : IsSatelliteOf P C K)
    (f : M ≃ₜ N) : IsSatelliteOf P (f '' C) (f '' K) := by
  obtain ⟨e, he, rfl⟩ := h
  exact ⟨f ∘ e, he.comp_isOpenEmbedding f.isOpenEmbedding, image_comp f e P⟩

/-- Property. A homeomorphism of the solid torus that preserves the core circle may be applied to
the pattern: the satellites stay the same, along other tubes. -/
theorem isSatelliteOf_image_pattern_iff
    (g : Circle × closedBall (0 : ℂ) 1 ≃ₜ Circle × closedBall (0 : ℂ) 1)
    (hg : g '' {x | (x.2 : ℂ) = 0} = {x | (x.2 : ℂ) = 0}) :
    IsSatelliteOf (g '' P) C K ↔ IsSatelliteOf P C K := by
  have key : ∀ (k : Circle × closedBall (0 : ℂ) 1 ≃ₜ Circle × closedBall (0 : ℂ) 1)
      (Q : Set (Circle × closedBall (0 : ℂ) 1)),
      k '' {x | (x.2 : ℂ) = 0} = {x | (x.2 : ℂ) = 0} → IsSatelliteOf (k '' Q) C K →
        IsSatelliteOf Q C K := by
    rintro k Q hk ⟨e, he, rfl⟩
    exact ⟨e ∘ k, he.comp_of_surjective k.isEmbedding k.surjective hk, image_comp e k Q⟩
  refine ⟨key g P hg, fun h => key g.symm (g '' P) ?_ ?_⟩
  · rw [← hg, ← image_comp, g.symm_comp_self, image_id, hg]
  · rwa [← image_comp, g.symm_comp_self, image_id]

end Construction

variable {K C : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}

/-- Link (satellite knots). A subset of the 3-sphere is a satellite knot, in the sense of
`Knot.IsSatellite`, exactly when it is a tame satellite of some non-trivial knot with some
essential pattern. -/
theorem isSatellite_iff_exists_isSatelliteOf :
    IsSatellite K ↔ IsTame K ∧ ∃ P C, IsPattern P ∧ IsKnotted C ∧ IsSatelliteOf P C K := by
  constructor
  · rintro ⟨e, P, he, hC, hP, hK, rfl⟩
    exact ⟨hK, P, _, hP, hC, e, he, rfl⟩
  · rintro ⟨hK, P, C, hP, hC, e, he, rfl⟩
    obtain rfl : e '' {x | (x.2 : ℂ) = 0} = C := he.2.1
    exact ⟨e, P, he, hC, hP, hK, rfl⟩

/-- Property. The companion of a satellite in the 3-sphere is a tame knot, and every tame knot is a
satellite of itself. -/
theorem isTame_iff_exists_isSatelliteOf : IsTame C ↔ ∃ P K, IsSatelliteOf P C K :=
  ⟨fun h => ⟨_, C, isSatelliteOf_core_iff.2 ⟨rfl, h⟩⟩, fun ⟨_, _, e, he, _⟩ => ⟨e, he⟩⟩

/-! ### The cable patterns -/

/-- The cable pattern of slope `p / q` is the image of the curve `z ↦ (z ^ q, z ^ p / 2)`. -/
theorem range_torusCurve (p q : ℤ) : range (SolidTorus.torusCurve p q) = cablePattern p q := by
  ext x
  constructor
  · rintro ⟨z, rfl⟩
    exact ⟨z, rfl, rfl⟩
  · rintro ⟨z, h1, h2⟩
    exact ⟨z, Prod.ext h1.symm (Subtype.ext h2.symm)⟩

/-- Value. The cable pattern of slope `0 / 1` is the longitude `S¹ × {1 / 2}`. -/
theorem cablePattern_zero_one : cablePattern 0 1 = {x | (x.2 : ℂ) = 1 / 2} := by
  ext x
  constructor
  · rintro ⟨z, -, h2⟩
    simpa using h2
  · intro h
    exact ⟨x.1, (zpow_one _).symm, by simpa using h⟩

/-- Value. The cable pattern of slope `1 / 0` is the meridian of radius `1 / 2` in the disc
`{1} × D²`. -/
theorem cablePattern_one_zero : cablePattern 1 0 = {x | x.1 = 1 ∧ ‖(x.2 : ℂ)‖ = 1 / 2} := by
  have h : cablePattern 1 0 = range (Pattern.windingCurve 0) := by
    rw [Pattern.range_windingCurve_eq_setOf]
    simp [cablePattern]
  rw [h, Pattern.range_windingCurve_zero]
  rfl

/-- Property. A cable pattern lies on the torus of radius `1 / 2`. -/
theorem norm_snd_of_mem_cablePattern {p q : ℤ} {x : Circle × closedBall (0 : ℂ) 1}
    (h : x ∈ cablePattern p q) : ‖(x.2 : ℂ)‖ = 1 / 2 := by
  obtain ⟨z, -, h2⟩ := h
  rw [h2, norm_div, norm_zpow, Circle.norm_coe, one_zpow]
  norm_num

/-- Value. The pairs `(p, q)` and `(-p, -q)` give the same pattern, run in opposite directions. -/
theorem cablePattern_neg_neg (p q : ℤ) : cablePattern (-p) (-q) = cablePattern p q := by
  have key : ∀ p q : ℤ, cablePattern p q ⊆ cablePattern (-p) (-q) := by
    rintro p q x ⟨z, h1, h2⟩
    exact ⟨z⁻¹, by rw [h1, inv_zpow', neg_neg], by rw [h2, Circle.coe_inv, inv_zpow', neg_neg]⟩
  refine Subset.antisymm ?_ (key p q)
  simpa using key (-p) (-q)

/-- Value (twists). The twist `(z, w) ↦ (z, z ^ k w)` of the solid torus carries the pattern of
slope `p / q` to that of slope `(p + k q) / q`. -/
theorem solidTorusTwist_image_cablePattern (k p q : ℤ) :
    solidTorusTwist k '' cablePattern p q = cablePattern (p + k * q) q := by
  have h : ∀ z : Circle, solidTorusTwist k (SolidTorus.torusCurve p q z) =
      SolidTorus.torusCurve (p + k * q) q z := fun z => by
    refine Prod.ext rfl (Subtype.ext ?_)
    show (((z ^ q) ^ k : Circle) : ℂ) * ((z : ℂ) ^ p / 2) = (z : ℂ) ^ (p + k * q) / 2
    rw [← zpow_mul, Circle.coe_zpow, zpow_add₀ (Circle.coe_ne_zero z), mul_comm k q]
    ring
  rw [← range_torusCurve, ← range_torusCurve, ← range_comp]
  exact congrArg range (funext h)

/-- Property (twists). A satellite with the cable pattern of slope `p / q` is also one with the
cable pattern of slope `(p + k q) / q`, along a tube with `k` more twists: the framing of the tube
is not part of the construction. -/
theorem isSatelliteOf_cablePattern_add_iff {M : Type*} [TopologicalSpace M] {C K : Set M}
    (k p q : ℤ) :
    IsSatelliteOf (cablePattern (p + k * q) q) C K ↔ IsSatelliteOf (cablePattern p q) C K := by
  have key : ∀ k p : ℤ, IsSatelliteOf (cablePattern (p + k * q) q) C K →
      IsSatelliteOf (cablePattern p q) C K := by
    rintro k p ⟨e, he, rfl⟩
    refine ⟨e ∘ solidTorusTwist k, he.comp_of_surjective (isEmbedding_solidTorusTwist k)
      (surjective_solidTorusTwist k) (image_solidTorusTwist_core k), ?_⟩
    rw [image_comp, solidTorusTwist_image_cablePattern]
  refine ⟨key k p, fun h => key (-k) (p + k * q) ?_⟩
  rwa [neg_mul, add_neg_cancel_right]

/-- Property. For coprime `p` and `q` the cable pattern is a tame knot in the solid torus. -/
theorem exists_isTube_cablePattern {p q : ℤ} (h : IsCoprime p q) :
    ∃ ν, IsTube (cablePattern p q) ν := by
  rw [← range_torusCurve]
  exact SolidTorus.exists_isTube_range_torusCurve h

/-- Property. For coprime `p` and `q` the cable pattern is essential in the solid torus, a pattern
in the sense of `Knot.IsPattern`, exactly when it runs at least twice along the solid torus. -/
theorem isPattern_cablePattern_iff {p q : ℤ} (h : IsCoprime p q) :
    IsPattern (cablePattern p q) ↔ 1 < |q| := by
  constructor
  · intro hP
    by_contra hq
    have h1 := abs_le.1 (not_lt.1 hq)
    -- up to the direction the pattern is a graph over the core or a meridian
    have hgraph : ∀ m : ℤ, ¬ IsPattern (cablePattern m 1) := fun m hm => by
      have hset : cablePattern m 1 = {x | (x.2 : ℂ) = ((x.1 ^ m : Circle) : ℂ) / 2} := by
        ext x
        constructor
        · rintro ⟨z, h1, h2⟩
          rw [zpow_one] at h1
          show (x.2 : ℂ) = ((x.1 ^ m : Circle) : ℂ) / 2
          rw [h1, h2, Circle.coe_zpow]
        · intro hx
          exact ⟨x.1, (zpow_one _).symm, by rw [← Circle.coe_zpow]; exact hx⟩
      rw [hset] at hm
      have hz : Continuous fun ζ : Circle => ζ ^ m := continuous_zpow m
      refine not_isPattern_graph (g := fun ζ : Circle => ((ζ ^ m : Circle) : ℂ) / 2)
        ((continuous_subtype_val.comp hz).div_const 2) (fun ζ => ?_) hm
      rw [norm_div, Circle.norm_coe]
      norm_num
    obtain rfl | rfl | rfl : q = -1 ∨ q = 0 ∨ q = 1 := by omega
    · exact hgraph (-p) (by rw [← cablePattern_neg_neg, neg_neg]; exact hP)
    · rw [isCoprime_zero_right, Int.isUnit_iff] at h
      have hmer : ¬ IsPattern (cablePattern 1 0) := by
        rw [cablePattern_one_zero]
        exact not_isPattern_meridianCircle
      rcases h with rfl | rfl
      · exact hmer hP
      · exact hmer (by rw [← cablePattern_neg_neg, neg_zero]; exact hP)
    · exact hgraph p hP
  · intro hq
    have h1 := SolidTorus.exists_isTube_range_torusCurve h
    rw [← range_torusCurve]
    refine isPattern_range_of_fst_eq_zpow (n := q) ?_ ?_ ?_ (SolidTorus.continuous_torusCurve p q)
      (SolidTorus.injective_torusCurve h) (fun _ => rfl) h1
    all_goals rintro rfl; norm_num at hq

/-! ### Cables as satellites -/

variable {k c : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}

/-- Property (cables). The curve of type `(p, q)` on the boundary torus of a tube of a knot is a
satellite of the knot with the cable pattern of slope `p / q`. -/
theorem isSatelliteOf_cablePattern_of_isTorusCurve {T : Tube k} {p q : ℤ}
    (h : T.IsTorusCurve p q c) : IsSatelliteOf (cablePattern p q) k.carrier c.carrier := by
  have hk : k.carrier = range (k 0) := iSup_unique _
  have hc : c.carrier = range (c 0) := iSup_unique _
  let e : Circle × closedBall (0 : ℂ) 1 → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
    fun x => T.circleTubeMap (x.1, 2 * (x.2 : ℂ))
  have he : ∀ (t : ℝ) (w : closedBall (0 : ℂ) 1), e (Circle.exp t, w) = T 0 (t, 2 * (w : ℂ)) :=
    fun t w => T.circleTubeMap_exp t _
  have hemb : IsEmbedding e := by
    refine T.isOpenEmbedding_circleTubeMap.isEmbedding.comp
      (Continuous.isClosedEmbedding (by fun_prop) fun x y hxy => ?_).isEmbedding
    have h2 : 2 * (x.2 : ℂ) = 2 * (y.2 : ℂ) := (Prod.mk.inj hxy).2
    exact Prod.ext (Prod.mk.inj hxy).1 (Subtype.ext (by linear_combination h2 / 2))
  refine ⟨e, IsTube.of_isEmbedding hemb ?_, ?_⟩
  · rw [hk]
    ext x
    constructor
    · rintro ⟨⟨z, w⟩, hw, rfl⟩
      have hw' : (w : ℂ) = 0 := hw
      refine ⟨Complex.arg z, ?_⟩
      rw [← Circle.exp_arg z, he, hw', mul_zero, T.core, Circle.exp_arg]
    · rintro ⟨t, rfl⟩
      exact ⟨(Circle.exp t, ⟨0, by simp⟩), rfl, by rw [he, mul_zero, T.core]⟩
  · have key : ∀ t : ℝ, e (SolidTorus.torusCurve p q (Circle.exp t)) = c 0 t := fun t => by
      have h1 : Circle.exp t ^ q = Circle.exp (q * t) := by
        rw [← zsmul_eq_mul, Circle.exp_zsmul]
      have h2 : 2 * ((Circle.exp t : ℂ) ^ p / 2) =
          Complex.exp (((p : ℝ) * t : ℝ) * Complex.I) := by
        rw [mul_div_cancel₀ _ two_ne_zero, Circle.coe_exp, ← Complex.exp_int_mul]
        congr 1
        push_cast
        ring
      rw [h t, ← h2]
      show e (Circle.exp t ^ q, _) = _
      rw [h1, he]
    rw [hc, ← range_torusCurve, ← range_comp]
    ext x
    constructor
    · rintro ⟨z, rfl⟩
      exact ⟨Complex.arg z, by rw [← key, Circle.exp_arg]; rfl⟩
    · rintro ⟨t, rfl⟩
      exact ⟨Circle.exp t, key t⟩

/-- Example (torus knots). The torus knot `T(p, q)` is a satellite of the unknot with the cable
pattern of slope `p / q`. -/
theorem isSatelliteOf_cablePattern_torusKnot (p q : ℤ) (h : Int.gcd p q = 1) :
    IsSatelliteOf (cablePattern p q) sphereUnknot (torusKnot p q h).carrier := by
  have h1 := isSatelliteOf_cablePattern_of_isTorusCurve (isTorusCurve_sphereTube_torusKnot p q h)
  rwa [SphereTube.greatCircle_eq_unknot_toSphere,
    OpenBook.carrier_unknot_toSphere_eq_sphereUnknot] at h1

end Published3
