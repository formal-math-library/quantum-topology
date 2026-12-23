import Canon.Published2.Hyperbolic.BoundaryAction

/-!
# Tests for the action on the sphere at infinity

The reflection in a wall fixes exactly the points at infinity of this wall.  The half-turn about a
point of the hyperbolic plane, the product of two reflections in perpendicular lines, acts on the
circle at infinity as the antipodal map.
-/

namespace Published2.Hyperbolic.BoundaryActionSanity

open KleinModel MinkowskiSpace

variable {n : ℕ} {S W : Type*} [Group W] {M : CoxeterMatrix S} {e : S → Fin (n + 1) → ℝ}
  (h : Coxeter.IsMirrorSystem (-form (n + 1)) M e) (cs : CoxeterSystem M W)

/-- The action on the sphere at infinity is that on the lines of the light cone. -/
theorem exists_smul_boundaryAction (w : W) (x : idealSphere n) : ∃ c : ℝ,
    h.reflectionRepresentation cs w x = c • (boundaryAction h cs w x : Fin (n + 1) → ℝ) := by
  have h1 : (boundaryAction h cs w x : Fin (n + 1) → ℝ) =
    (h.reflectionRepresentation cs w x 0)⁻¹ • h.reflectionRepresentation cs w x := rfl
  have h2 := (boundaryAction h cs w x).2.2
  refine ⟨h.reflectionRepresentation cs w x 0, ?_⟩
  rw [h1, smul_inv_smul₀]
  intro h0
  rw [h1, Pi.smul_apply, h0, smul_zero] at h2
  exact zero_ne_one h2

/-- The reflection in a wall fixes exactly the points at infinity of this wall. -/
theorem boundaryAction_simple_eq_iff (s : S) (x : idealSphere n) :
    boundaryAction h cs (cs.simple s) x = x ↔ form (n + 1) (e s) x = 0 := by
  constructor
  · intro hx
    obtain ⟨c, hc⟩ := exists_smul_boundaryAction h cs (cs.simple s) x
    rw [hx, h.reflectionRepresentation_simple] at hc
    have h1 := congrArg (fun y => form (n + 1) y x) hc
    have h2 : form (n + 1) x x = 0 := x.2.1
    simpa [h2] using h1
  · intro hx
    refine Subtype.ext ?_
    change centralProjection (h.reflectionRepresentation cs (cs.simple s) x) = x
    rw [h.reflectionRepresentation_simple]
    simp [hx, centralProjection, x.2.2]

/-- The normals of two perpendicular lines of the hyperbolic plane. -/
theorem isMirrorSystem_perpendicular :
    Coxeter.IsMirrorSystem (-form (2 + 1)) (CoxeterMatrix.I 0) ![![0, 1, 0], ![0, 0, 1]] := by
  have h3 (x y : Fin 3 → ℝ) : form 3 x y = x 0 * y 0 - x 1 * y 1 - x 2 * y 2 := by
    simp [form_eq_sum, Fin.sum_univ_succ]
    ring
  refine ⟨⟨fun x y => ?_⟩, fun s t _ => ?_, fun s t h0 => ?_⟩
  · simp [h3, mul_comm]
  · fin_cases s <;> fin_cases t <;> simp [h3, CoxeterMatrix.I]
  · fin_cases s <;> fin_cases t <;> simp [CoxeterMatrix.I] at h0

/-- **A half-turn.**  The product of the reflections in two perpendicular lines of the hyperbolic
plane acts on the circle at infinity as the antipodal map. -/
theorem boundaryAction_half_turn (cs : CoxeterSystem (CoxeterMatrix.I 0) W) (x : idealSphere 2) :
    (boundaryAction isMirrorSystem_perpendicular cs (cs.simple 0 * cs.simple 1) x : Fin 3 → ℝ) =
      ![1, -x.1 1, -x.1 2] := by
  have h3 (x y : Fin 3 → ℝ) : form 3 x y = x 0 * y 0 - x 1 * y 1 - x 2 * y 2 := by
    simp [form_eq_sum, Fin.sum_univ_succ]
    ring
  have hx : (x : Fin 3 → ℝ) = ![1, x.1 1, x.1 2] := by
    ext i
    fin_cases i
    exacts [x.2.2, rfl, rfl]
  have h1 : isMirrorSystem_perpendicular.reflectionRepresentation cs
      (cs.simple 0 * cs.simple 1) x = ![1, -x.1 1, -x.1 2] := by
    rw [map_mul, Module.End.mul_apply, Coxeter.IsMirrorSystem.reflectionRepresentation_simple,
      Coxeter.IsMirrorSystem.reflectionRepresentation_simple, hx]
    ext i
    fin_cases i <;> simp [h3] <;> ring
  change centralProjection (isMirrorSystem_perpendicular.reflectionRepresentation cs _ x) = _
  rw [h1]
  simp [centralProjection]

end Published2.Hyperbolic.BoundaryActionSanity
