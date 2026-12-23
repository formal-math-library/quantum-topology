/-
Tests for lens spaces glued from two solid tori.
-/
import Canon.Lemmas.FurtherNotions.LensSkein.OrientedLens
import Canon.Skein.LensSpace.Gluing

/-!
# Tests for lens spaces glued from two solid tori

* The glued space is the lens space `L(p, q)`, the oriented quotient of the sphere; for `p = 1` it
  is the sphere, for `p ≥ 2` it is not simply connected.
* The two closed solid tori of radius `1` cover it and meet in their boundary tori, which are glued
  by the matrix `(a p; b q)`; the meridian of the first is the curve of slope `(p, q)` of the
  second.
-/

namespace FurtherNotions.LensGluingSanity

open Set Function Skein Skein.Lens Manifold3
open scoped Manifold ContDiff

variable {a b q : ℤ}

/-- The glued space, with its orientation, is the lens space `L(p, q)`: the quotient of the sphere
by the rotation `(z, w) ↦ (ζ z, ζ ^ q w)`. -/
theorem isOrientedLensSpace {p : ℕ} (h : a * q - b * p = -1) (hp : 0 < p) :
    IsOrientedLensSpace p q (GluedLensSpace.orientation h) :=
  (GluedLensSpace.isTorusGluing h).isOrientedLensSpace hp

/-- The fundamental group of the glued space has `p` elements. -/
theorem card_fundamentalGroup {p : ℕ} (h : a * q - b * p = -1) (hp : 0 < p) (P : GluedLensSpace h) :
    Nat.card (FundamentalGroup (GluedLensSpace h) P) = p := by
  obtain ⟨-, π, hπ, -⟩ := isOrientedLensSpace h hp
  exact hπ.card_fundamentalGroup hp P

/-- For `p ≥ 2` the glued space is not simply connected, so it is not the sphere. -/
theorem not_simplyConnectedSpace {p : ℕ} (h : a * q - b * p = -1) (hp : 2 ≤ p) :
    ¬ SimplyConnectedSpace (GluedLensSpace h) := fun _ => by
  obtain ⟨P⟩ : Nonempty (GluedLensSpace h) := inferInstance
  have h1 := card_fundamentalGroup h (by omega) P
  rw [Nat.card_of_subsingleton (1 : FundamentalGroup (GluedLensSpace h) P)] at h1
  omega

/-- For `p = 1` the glued space is the oriented sphere. -/
theorem exists_diffeomorph_sphere (h : a * q - b * 1 = -1) :
    ∃ Φ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ^∞⟮𝓡 3,
        ((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)⟯ GluedLensSpace h,
      (Manifold.sphereOrientation 3).Preserves (GluedLensSpace.orientation h) Φ := by
  have hc : IsCover 1 q (Manifold.sphereOrientation 3)
      (id : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → _) := by
    refine ⟨contMDiff_id, surjective_id, Manifold.Orientation.Preserves.id _, fun x y => ?_⟩
    have e : Circle.exp (2 * Real.pi / (1 : ℕ)) = 1 := by simp
    simp only [e, one_zpow, Circle.coe_one, one_mul, exists_const, id_eq]
    exact ⟨fun hxy => by simp [hxy], fun hxy => Subtype.ext (ext_coords hxy.1.symm hxy.2.symm)⟩
  obtain ⟨Φ, hΦ, -⟩ := (isTorusGluing_tubeChart hc one_ne_zero h).exists_diffeomorph
    (GluedLensSpace.isTorusGluing h)
  exact ⟨Φ, hΦ⟩

/-- The boundary tori of the two solid tori of radius `1` are glued by the matrix `(a p; b q)`. -/
theorem first_boundary {p : ℤ} (h : a * q - b * p = -1) (l m : Circle) :
    GluedLensSpace.first h (shell ((l, m), 0)) =
      GluedLensSpace.second h (shell ((l ^ a * m ^ p, l ^ b * m ^ q), 0)) :=
  ((GluedLensSpace.isTorusGluing h).glue ((l, m), 0)).trans
    (by simp [torusFlip, Torus.linMap])

/-- The curve of slope `(p, q)` on the boundary of the second solid torus is a meridian of the
first: it bounds a disc there. -/
theorem exists_disc {p : ℤ} (h : a * q - b * p = -1) :
    ∃ f : ℂ → (Circle × ℝ) × ℝ, Continuous f ∧ ∀ z : Circle,
      GluedLensSpace.first h (f z) = GluedLensSpace.second h (shell ((z ^ p, z ^ q), 0)) :=
  ⟨fun z => ((1, z.re), -z.im), by fun_prop, fun z => by
    have h1 := first_boundary h 1 z
    rw [one_zpow, one_zpow, one_mul, one_mul] at h1
    rw [← h1]
    simp [shell]⟩

/-- The two closed solid tori of radius `1` cover the lens space. -/
theorem closedTori_union {p : ℤ} (h : a * q - b * p = -1) :
    GluedLensSpace.first h '' {x | x.1.2 ^ 2 + x.2 ^ 2 ≤ 1} ∪
      GluedLensSpace.second h '' {x | x.1.2 ^ 2 + x.2 ^ 2 ≤ 1} = univ := by
  have hT := GluedLensSpace.isTorusGluing h
  have key : ∀ x : (Circle × ℝ) × ℝ, ¬ x.1.2 ^ 2 + x.2 ^ 2 ≤ 1 → ∃ w, shell w = x ∧ 0 < w.2 :=
    fun x hx => by
      obtain ⟨w, rfl⟩ := not_not.1 (mt mem_innerTorus_of_notMem_range
        fun h0 => hx (mem_innerTorus.1 h0).le)
      exact ⟨w, rfl, not_le.1 (mt shell_mem_closedTorus.2 hx)⟩
  refine eq_univ_of_forall fun z => ?_
  obtain ⟨x | x, rfl⟩ := hT.surjective_sumElim z <;> by_cases hx : x.1.2 ^ 2 + x.2 ^ 2 ≤ 1
  · exact Or.inl ⟨x, hx, rfl⟩
  · obtain ⟨w, rfl, hw⟩ := key x hx
    exact Or.inr ⟨_, shell_mem_closedTorus.2 (neg_nonpos.2 hw.le), (hT.glue w).symm⟩
  · exact Or.inr ⟨x, hx, rfl⟩
  · obtain ⟨w, rfl, hw⟩ := key x hx
    exact Or.inl ⟨_, shell_mem_closedTorus.2 (neg_nonpos.2 hw.le), (hT.symm.glue w).symm⟩

/-- The two closed solid tori of radius `1` meet in their common boundary torus. -/
theorem closedTori_inter {p : ℤ} (h : a * q - b * p = -1) :
    GluedLensSpace.first h '' {x | x.1.2 ^ 2 + x.2 ^ 2 ≤ 1} ∩
      GluedLensSpace.second h '' {x | x.1.2 ^ 2 + x.2 ^ 2 ≤ 1} =
        range fun w : Circle × Circle => GluedLensSpace.first h (shell (w, 0)) := by
  have hT := GluedLensSpace.isTorusGluing h
  ext z
  constructor
  · rintro ⟨⟨x, hx, rfl⟩, y, hy, hxy⟩
    obtain ⟨w, rfl, rfl⟩ := hT.eq_iff.1 hxy.symm
    have h1 := shell_mem_closedTorus.1 hx
    have h2 : -w.2 ≤ 0 := shell_mem_closedTorus.1 hy
    exact ⟨w.1, congrArg (fun t => GluedLensSpace.first h (shell (w.1, t)))
      (le_antisymm (neg_nonpos.1 h2) h1)⟩
  · rintro ⟨w, rfl⟩
    exact ⟨⟨_, shell_mem_closedTorus.2 le_rfl, rfl⟩, _,
      shell_mem_closedTorus.2 (neg_nonpos.2 le_rfl), (hT.glue (w, 0)).symm⟩

end FurtherNotions.LensGluingSanity
