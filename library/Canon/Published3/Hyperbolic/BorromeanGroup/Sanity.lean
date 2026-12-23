/-
Tests for the group of the Borromean rings.
-/
import Canon.Lemmas.Knot.BorromeanComplement
import Canon.Published3.Hyperbolic.BorromeanGroup

/-!
# Tests for the group of the Borromean rings

* The orbit space of the group is homeomorphic to the complement of the Borromean rings in `S³`.
* No element of the group except `1` has a fixed point.
* The translations `z ↦ z + 2` and `z ↦ z + 4 i` belong to the group.  The half turn around the axis
  over `0`, a product of reflections in two different great spheres, does not.
-/

namespace Published3.Hyperbolic

open Complex Matrix
open _root_.Hyperbolic (UpperHalfSpace moebius)
open _root_.Hyperbolic.Borromean

/-- The six planes of the library. -/
def faceIndex : Fin 3 × Fin 2 ≃ Fin 6 where
  toFun i := ![![0, 1], ![2, 5], ![3, 4]] i.1 i.2
  invFun f := ![(0, 0), (0, 1), (1, 0), (2, 0), (2, 1), (1, 1)] f
  left_inv := by decide
  right_inv := by decide

theorem reflection_borromeanFace (i : Fin 3 × Fin 2) :
    (borromeanFace i).reflection = refl (faceIndex i) := by
  refine congrArg (moebius · * _root_.Hyperbolic.reflection) (Subtype.ext ?_)
  ext j l
  refine Eq.trans ?_ (GaussianInt.toComplex_def (reflMatrix (faceIndex i) j l)).symm
  obtain ⟨c, a⟩ := i
  fin_cases c <;> fin_cases a <;> fin_cases j <;> fin_cases l <;>
    simp [OrientedPlane.reflectionMatrix, borromeanFace, faceIndex, reflMatrix, Complex.ext_iff]

/-- The order of the three great spheres is reversed in the library. -/
def reverse : (Fin 3 → ℤˣ) →* (Fin 3 → ℤˣ) :=
  MonoidHom.pi fun c => Pi.evalMonoidHom _ c.rev

theorem reverse_sign_colour_faceIndex (i : Fin 3 × Fin 2) :
    reverse (Pi.mulSingle i.1 (-1)) = sign (colour (faceIndex i)) := by
  revert i
  decide

theorem reverse_eq_one {v : Fin 3 → ℤˣ} : reverse v = 1 ↔ v = 1 := by
  revert v
  decide

/-- The group is the one for which the library proves that the orbit space is the complement of the
Borromean rings. -/
theorem borromeanGroup_eq : borromeanGroup = _root_.Hyperbolic.Borromean.group := by
  let r := FreeGroup.lift fun i => (borromeanFace i).reflection
  let s := FreeGroup.lift fun i : Fin 3 × Fin 2 => (Pi.mulSingle i.1 (-1) : Fin 3 → ℤˣ)
  have h : labelled = (r.prod (reverse.comp s)).range := by
    have e : r.prod (reverse.comp s) =
        FreeGroup.lift fun i => (refl (faceIndex i), sign (colour (faceIndex i))) :=
      FreeGroup.ext_hom _ _ fun i => by
        simp [r, s, reflection_borromeanFace, reverse_sign_colour_faceIndex]
    rw [e, FreeGroup.range_lift_eq_closure, labelled]
    exact congrArg _ (faceIndex.surjective.range_comp fun f => (refl f, sign (colour f))).symm
  ext g
  change (∃ w, s w = 1 ∧ r w = g) ↔ (g, 1) ∈ labelled
  simp only [h, MonoidHom.mem_range, MonoidHom.prod_apply, Prod.mk.injEq, MonoidHom.comp_apply,
    reverse_eq_one, and_comm]

/-- The orbit space of the group is the complement of the Borromean rings. -/
theorem nonempty_complement_homeomorph :
    Nonempty (↥Knot.borromeanRings.complement ≃ₜ
      MulAction.orbitRel.Quotient borromeanGroup UpperHalfSpace) := by
  rw [borromeanGroup_eq]
  exact Knot.nonempty_homeomorph_complement_borromeanRings

/-- An element of the group with a fixed point is the identity. -/
theorem eq_one_of_mem_borromeanGroup {g : UpperHalfSpace ≃ᵢ UpperHalfSpace}
    (hg : g ∈ borromeanGroup) {p : UpperHalfSpace} (hp : g p = p) : g = 1 :=
  _root_.Hyperbolic.Borromean.eq_one_of_mem_group_of_apply_eq (borromeanGroup_eq ▸ hg) hp

/-- The half turn around the axis over `0`, the product of the reflections in `Re z = 0` and in
`Im z = 0`, does not belong to the group. -/
theorem halfTurn_notMem_borromeanGroup :
    (borromeanFace (0, 0)).reflection * (borromeanFace (1, 0)).reflection ∉ borromeanGroup := by
  rw [reflection_borromeanFace, reflection_borromeanFace]
  change refl 0 * refl 2 ∉ borromeanGroup
  intro h
  have e : ∀ p, ((refl 0 * refl 2) p).z = -p.z ∧ ((refl 0 * refl 2) p).t = p.t := fun p => by
    change (refl 0 (refl 2 p)).z = _ ∧ (refl 0 (refl 2 p)).t = _
    simp [refl_zero_apply_z, refl_two_apply_z, refl_zero_apply_t, refl_two_apply_t]
  have h1 := eq_one_of_mem_borromeanGroup h (p := .mk 0 1 one_pos)
    (UpperHalfSpace.ext ((e _).1.trans (by simp)) (e _).2)
  have h2 := (e (.mk 1 1 one_pos)).1
  rw [h1] at h2
  simp [Complex.ext_iff] at h2
  norm_num at h2

/-- The translation `z ↦ z + 2`, the product of the two reflections in the first great sphere,
belongs to the group. -/
theorem exists_mem_borromeanGroup_add_two :
    ∃ g ∈ borromeanGroup, ∀ p, (g p).z = p.z + 2 ∧ (g p).t = p.t := by
  refine ⟨_, ⟨.of (0, 1) * .of (0, 0), ?_, rfl⟩, fun p => ?_⟩
  · change FreeGroup.lift _ _ = _
    simp [← Pi.mulSingle_mul]
  · simp only [map_mul, FreeGroup.lift_apply_of, reflection_borromeanFace]
    change (refl 1 (refl 0 p)).z = _ ∧ (refl 1 (refl 0 p)).t = _
    simp [refl_zero_apply_z, refl_one_apply_z, refl_zero_apply_t, refl_one_apply_t, add_comm]

/-- The translation `z ↦ z + 4 i` belongs to the group.  It is the square of a product of two
reflections in different great spheres. -/
theorem exists_mem_borromeanGroup_add_four :
    ∃ g ∈ borromeanGroup, ∀ p, (g p).z = p.z + 4 * I ∧ (g p).t = p.t := by
  refine ⟨_, ⟨(.of (2, 0) * .of (1, 0)) * (.of (2, 0) * .of (1, 0)), ?_, rfl⟩, fun p => ?_⟩
  · change FreeGroup.lift _ _ = _
    simp only [map_mul, FreeGroup.lift_apply_of]
    decide
  · simp only [map_mul, FreeGroup.lift_apply_of, reflection_borromeanFace]
    change (refl 3 (refl 2 (refl 3 (refl 2 p)))).z = _ ∧ (refl 3 (refl 2 (refl 3 (refl 2 p)))).t = _
    simp only [refl_three_apply_z, refl_two_apply_z, refl_three_apply_t, refl_two_apply_t]
    simp
    ring

end Published3.Hyperbolic
