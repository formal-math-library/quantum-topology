/-
Tests for local systems on the circle.
-/
import Canon.Lemmas.Triangulation.HollowTriangleShear
import Canon.Published2.CircleHolonomy
import Canon.Published2.LocalCoefficients.Monodromy
import Canon.Topology.FibersOverCircle.Sanity

/-!
# Tests for local systems on the circle

* Values: the loop that runs `k` times around the circle; the pull-back by a power map.
* Classification: every homomorphism from the fundamental group to a group is one of these, for
  exactly one holonomy; two of them are isomorphic exactly when the holonomies are conjugate.
* Rank one: there is a flat section, not zero, only when the holonomy is `1`; every system of local
  coefficients of rank one has such a monodromy.
* The triangulated circle, the boundary of a triangle.
-/

namespace Published2.CircleHolonomySanity

open CategoryTheory AbstractSimplicialComplex CircleHolonomy LocalCoefficients Multiplicative
open scoped unitInterval Real

variable {G : Type*} [Group G]

/-- Value. The loop that runs `k` times counterclockwise around the circle acts as `g ^ k`. -/
theorem localSystem_loop (g : G) (a : ℝ) (k : ℤ) : ∃ γ : Path (Circle.exp a) (Circle.exp a),
    (∀ t : I, γ t = Circle.exp (a + k * t * (2 * π))) ∧
      localSystem g (Circle.exp a)
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) = g ^ k := by
  obtain ⟨γ, hγ, h⟩ := Circle.windingNumber_loop a k
  refine ⟨γ, hγ, ?_⟩
  rw [localSystem, MonoidHom.comp_apply, h, zpowersHom_apply, toAdd_ofAdd]

/-- Classification. Every homomorphism from the fundamental group of the circle to a group is the
local system of exactly one holonomy. -/
theorem existsUnique_localSystem (z : Circle) (f : FundamentalGroup Circle z →* G) :
    ∃! g : G, localSystem g z = f := by
  obtain ⟨γ, hγ⟩ := (Circle.windingNumber_bijective z).2 (ofAdd 1)
  refine ⟨f γ, MonoidHom.ext fun δ => ?_, fun g hg => ?_⟩
  · have hδ : δ = γ ^ toAdd (Circle.windingNumber z δ) :=
      (Circle.windingNumber_bijective z).1 (by
        rw [map_zpow, hγ, ← ofAdd_zsmul, smul_eq_mul, mul_one, ofAdd_toAdd])
    conv_rhs => rw [hδ, map_zpow]
    rfl
  · rw [← hg, localSystem, MonoidHom.comp_apply, hγ, zpowersHom_apply, toAdd_ofAdd, zpow_one]

/-- Property. Two local systems on the circle are isomorphic exactly when their holonomies are
conjugate. -/
theorem exists_conj_iff (g g' : G) (z : Circle) :
    (∃ h : G, ∀ γ, h * localSystem g z γ * h⁻¹ = localSystem g' z γ) ↔ IsConj g g' := by
  obtain ⟨γ, hγ⟩ := (Circle.windingNumber_bijective z).2 (ofAdd 1)
  have hv : ∀ g : G, localSystem g z γ = g := fun g => by
    rw [localSystem, MonoidHom.comp_apply, hγ, zpowersHom_apply, toAdd_ofAdd, zpow_one]
  rw [isConj_iff]
  refine exists_congr fun h => ⟨fun H => ?_, fun H δ => ?_⟩
  · rw [← hv g, H, hv]
  · rw [localSystem, localSystem, MonoidHom.comp_apply, MonoidHom.comp_apply, zpowersHom_apply,
      zpowersHom_apply, ← H, conj_zpow]

/-- Property. The pull-back by the power map `w ↦ w ^ n` has the holonomy `g ^ n`. -/
theorem localSystem_comp_map_zpow (g : G) (n : ℤ) (z : Circle) :
    (localSystem g (z ^ n)).comp
        (FundamentalGroup.map (⟨fun w => w ^ n, continuous_zpow n⟩ : C(Circle, Circle)) z) =
      localSystem (g ^ n) z := by
  ext γ
  change zpowersHom G g (Circle.windingNumber (z ^ n) _) = zpowersHom G (g ^ n) _
  rw [Circle.windingNumber_map_zpow, zpowersHom_apply, zpowersHom_apply, toAdd_zpow, smul_eq_mul,
    zpow_mul]

/-- Non-example. The trivial local system does not have a holonomy different from `1`. -/
theorem localSystem_ne_one {g : G} (hg : g ≠ 1) (z : Circle) : localSystem g z ≠ 1 := fun h =>
  hg ((existsUnique_localSystem z (1 : FundamentalGroup Circle z →* G)).unique h
    (MonoidHom.ext fun _ => one_zpow _))

/-- Rank one. The local system of rank one with holonomy `c` over a field has a flat section, not
zero, exactly when `c` is `1`. -/
theorem exists_flat_iff {k : Type*} [Field k] (c : kˣ) (z : Circle) :
    (∃ x : k, x ≠ 0 ∧ ∀ γ, (localSystem c z γ : k) * x = x) ↔ c = 1 := by
  constructor
  · rintro ⟨x, hx, h⟩
    by_contra hc
    refine localSystem_ne_one hc z (MonoidHom.ext fun γ => Units.ext ?_)
    exact mul_right_cancel₀ hx ((h γ).trans (one_mul x).symm)
  · rintro rfl
    exact ⟨1, one_ne_zero, fun γ => by simp [localSystem]⟩

/-- Link. The monodromy of a system of local coefficients of rank one on the circle is the
multiplication by the values of one of these local systems. -/
theorem exists_monodromy_ofUnits {R : Type} [CommRing R]
    (χ : FundamentalGroupoid Circle ⥤ SingleObj Rˣ) (z : Circle) :
    ∃ c : Rˣ, ∀ (γ : FundamentalGroup Circle z) (x : R),
      monodromy (ofUnits χ) z γ x = (localSystem c z γ : R) * x := by
  let f : FundamentalGroup Circle z →* Rˣ :=
    { toFun := fun γ => χ.map γ
      map_one' := χ.map_id _
      map_mul' := fun γ δ => χ.map_comp δ γ }
  obtain ⟨c, hc, -⟩ := existsUnique_localSystem z f
  refine ⟨c, fun γ x => ?_⟩
  rw [hc]
  rfl

/-- The triangulated circle. On the boundary of a triangle, wrapped once around the circle, the
local system sends a loop of winding number `n` to `g ^ n`. -/
theorem localSystem_comp_map_hollowTriangle (g : G) :
    ∃ h : C(hollowTriangle.stdRealization, Circle),
      (∀ x, h x = AddCircle.toCircle (hollowTriangleToCircle x)) ∧
        (localSystem g (h (hollowTriangle.vertex 0))).comp (FundamentalGroup.map h _) =
          (zpowersHom G g).comp hollowTriangleWinding := by
  let e : C(AddCircle (1 : ℝ), Circle) := ⟨AddCircle.toCircle, AddCircle.continuous_toCircle⟩
  refine ⟨e.comp hollowTriangleToCircle, fun _ => rfl, MonoidHom.ext fun γ => ?_⟩
  have h := (AddCircle.isAddQuotientCoveringMap_coe (1 : ℝ)).windingEquiv_map one_ne_zero
    Circle.isAddQuotientCoveringMap_exp (by positivity) e ⟨fun t => 2 * π * t, by fun_prop⟩
    (fun t => by
      change _ = AddCircle.toCircle (t : AddCircle (1 : ℝ))
      rw [AddCircle.toCircle_apply_mk, div_one]
      rfl) 1
    (fun t => by simp [mul_add]) (hollowTriangleToCircle (hollowTriangle.vertex 0))
    (FundamentalGroup.map hollowTriangleToCircle _ γ)
  refine congrArg (zpowersHom G g) ((Circle.windingNumber_eq_fundamentalGroupEquiv _ _).trans ?_)
  rw [FundamentalGroup.map_comp_apply]
  exact h.trans (zpow_one _)

end Published2.CircleHolonomySanity
