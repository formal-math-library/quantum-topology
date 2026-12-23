/-
Tests for `Canon.Published2.FreeSpectrum`: simplicial spheres and free spectra.
-/
import Canon.Published2.FreeSpectrum
import Canon.Lemmas.Links2.FreeSpectrum
import Canon.Lemmas.Links2.SimplicialSphere

/-!
# Tests for simplicial spheres and free spectra

* The sphere is the cube with its boundary collapsed. `S⁰` has two vertices, the spheres of higher
  dimension have one, and none of them is a point. `S¹` is the circle and `S¹ ∧ Sⁿ` is `Sⁿ⁺¹`.
* The free spectra at the level `n` are left adjoint to the level `n`.
* The levels of a free spectrum are points first, and then its smash products with the spheres.
-/

namespace Published2.FreeSpectrum.Sanity

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial Opposite

/-- The sphere is the cube `Δ[1]ⁿ` with its boundary collapsed to the base point. -/
theorem exists_isPushout_cube (n : ℕ) :
    ∃ p : SimplicialSphere.cube.{u} n ⟶ (sphere n).right,
      IsPushout (SimplicialSphere.cubeBoundary n).ι (toUnit _) p (sphere n).hom :=
  SimplicialSphere.exists_isQuotient_sphere n

/-- The sphere of dimension zero has two vertices. -/
theorem exists_vertex_ne : ∃ x : (sphere.{u} 0).right _⦋0⦌,
    x ≠ (sphere 0).hom.app (op ⦋0⦌) PUnit.unit := by
  obtain ⟨p, hp⟩ := SimplicialSphere.exists_isQuotient_sphere.{u} 0
  exact ⟨p.app (op ⦋0⦌) fun i => i.elim0,
    fun h => ((SimplicialSphere.app_eq_base_iff hp _).1 h).choose.elim0⟩

/-- The sphere of a positive dimension has one vertex. -/
theorem vertex_eq (n : ℕ) (x : (sphere.{u} (n + 1)).right _⦋0⦌) :
    x = (sphere (n + 1)).hom.app (op ⦋0⦌) PUnit.unit := by
  obtain ⟨p, hp⟩ := SimplicialSphere.exists_isQuotient_sphere.{u} (n + 1)
  obtain ⟨v, rfl⟩ | h := SimplicialSphere.exists_app_eq_or hp x
  · refine (SimplicialSphere.app_eq_base_iff hp v).2 ⟨0, ?_⟩
    rw [SSet.boundary_obj_eq_univ 0 1]
    trivial
  · exact h.symm

/-- No sphere is a point: its edge along the diagonal of the cube is not degenerate at the base
point. -/
theorem exists_edge_ne (n : ℕ) : ∃ x : (sphere.{u} n).right _⦋1⦌,
    x ≠ (sphere n).hom.app (op ⦋1⦌) PUnit.unit := by
  obtain ⟨p, hp⟩ := SimplicialSphere.exists_isQuotient_sphere.{u} n
  exact ⟨p.app (op ⦋1⦌) fun _ => SSet.stdSimplex.objMk (m := op ⦋1⦌) .id, fun h =>
    SSet.stdSimplex.notMem_boundary.{u} 1
      ((SimplicialSphere.app_eq_base_iff hp _).1 h).choose_spec⟩

/-- The sphere of dimension one is the circle `Δ[1]/∂Δ[1]`. -/
theorem sphere_one : sphere.{u} 1 = PointedSSet.circle :=
  rfl

/-- The smash product of the circle and a sphere is the next sphere. -/
theorem nonempty_circle_smash_iso (n : ℕ) :
    Nonempty (PointedSSet.smash.obj (PointedSSet.circle, sphere.{u} n) ≅ sphere (n + 1)) :=
  SimplicialSphere.nonempty_smash_sphere_iso n

/-- The free spectrum on `K` at the level `n` has the universal property that its maps to a spectrum
are the pointed maps of `K` to the level `n`. -/
theorem nonempty_adjunction (n : ℕ) : Nonempty (free.{u} n ⊣ evaluation n) :=
  ⟨adjunction n⟩

/-- The levels below `n` of a free spectrum at the level `n` are points. -/
theorem nonempty_level_iso_of_lt {m n : ℕ} (h : m < n) (K : PointedSSet.{u}) :
    Nonempty (((free n).obj K).X m ≅ 𝟙_ SSet) := by
  induction n generalizing m with
  | zero => exact absurd h m.not_lt_zero
  | succ n ih =>
    match m with
    | 0 => exact ⟨Iso.refl _⟩
    | m + 1 => exact ih (Nat.lt_of_succ_lt_succ h)

/-- The level `m + n` of a free spectrum on `K` at the level `n` is the smash product `Sᵐ ∧ K`. -/
theorem nonempty_level_iso (m n : ℕ) (K : PointedSSet.{u}) :
    Nonempty ((evaluation (m + n)).obj ((free n).obj K) ≅ PointedSSet.smash.obj (sphere m, K)) := by
  induction n with
  | zero => exact SimplicialSphere.nonempty_smashSphere_iso K m
  | succ n ih => exact ih

/-- The level `m + n` of the free spectrum on `S⁰` at the level `n` is the sphere `Sᵐ`. -/
theorem nonempty_level_sphere_iso (m n : ℕ) :
    Nonempty ((evaluation.{u} (m + n)).obj ((free n).obj (sphere 0)) ≅ sphere m) :=
  (nonempty_level_iso m n _).elim fun e =>
    (SimplicialSphere.nonempty_smash_zero_iso (sphere m)).elim fun e' => ⟨e ≪≫ e'⟩

end Published2.FreeSpectrum.Sanity
