/-
Tests of the Hantzsche–Wendt group and its action on the torus.
-/
import Canon.Lemmas.Links2.HantzscheWendt.Projection
import Canon.Published2.HantzscheWendt.Group

/-!
# Tests of the Hantzsche–Wendt group

The screw motions in coordinates and their squares; the orbits of the group are those in the
definition of the Hantzsche–Wendt manifold as a topological space; the holonomy group consists of
the identity and three half-turns; the action on the torus is free and induced by the screw motions.
-/

namespace Published2.HantzscheWendtSanity

open HantzscheWendt Manifold

/-- The screw motions in coordinates. -/
theorem screw_coordinates (x y z : ℝ) :
    screw 0 !₂[x, y, z] = !₂[x + 1 / 2, -y + 1 / 2, -z] ∧
      screw 1 !₂[x, y, z] = !₂[-x, y + 1 / 2, -z + 1 / 2] ∧
      screw 2 !₂[x, y, z] = !₂[-x + 1 / 2, -y, z + 1 / 2] := by
  simp [screw_apply]

/-- The square of a screw motion is the translation by a basis vector. -/
theorem screw_screw (i : Fin 3) (x : EuclideanSpace ℝ (Fin 3)) :
    screw i (screw i x) = x + .single i 1 := by
  ext j
  rw [screw_apply, screw_apply]
  fin_cases i <;> fin_cases j <;> simp <;> ring

/-- Two points lie in one orbit of the Hantzsche–Wendt group exactly when they are identified in the
Hantzsche–Wendt manifold, defined as a topological space. -/
theorem exists_mem_deckGroup_iff (x y : Fin 3 → ℝ) :
    (∃ A ∈ deckGroup, A (WithLp.toLp 2 x) = WithLp.toLp 2 y) ↔
      Manifold3.hantzscheWendtRel x y :=
  proj_eq_proj_iff.symm.trans proj_toLp_eq_iff

/-- No element of the Hantzsche–Wendt group but the identity has a fixed point. -/
theorem eq_one_of_apply_eq {A : EuclideanSpace ℝ (Fin 3) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin 3)}
    (hA : A ∈ deckGroup) {x : EuclideanSpace ℝ (Fin 3)} (h : A x = x) : A = 1 := by
  obtain ⟨n, rfl | ⟨i, rfl⟩⟩ := exists_eq_constVAdd hA
  · have h0 : WithLp.toLp 2 (fun i => (n i : ℝ)) = 0 := add_eq_right.1 h
    rw [h0]
    exact AffineIsometryEquiv.constVAdd_zero
  · exfalso
    have hi := congrArg (fun y => y i) h
    have h1 : (n i : ℝ) + (x i + 1 / 2) = x i := by
      refine Eq.trans ?_ hi
      change _ = (n i : ℝ) + screw i x i
      rw [screw_apply]
      fin_cases i <;> simp
    have h2 : (2 * n i + 1 : ℤ) = 0 := by
      exact_mod_cast (by linarith : (2 * n i + 1 : ℝ) = 0)
    lia

/-- The holonomy group consists of the identity and the half-turns about the coordinate axes. -/
theorem mem_holonomy_iff (L : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3)) :
    L ∈ holonomy ↔ L = 1 ∨ ∃ i, L = (ℝ ∙ EuclideanSpace.single i (1 : ℝ)).reflection := by
  constructor
  · rintro ⟨A, hA, rfl⟩
    obtain ⟨n, rfl | ⟨i, rfl⟩⟩ := exists_eq_constVAdd hA
    · exact .inl rfl
    · exact .inr ⟨i, rfl⟩
  · rintro (rfl | ⟨i, rfl⟩)
    · exact one_mem _
    · exact ⟨screw i, Subgroup.subset_closure (.inl ⟨i, rfl⟩), rfl⟩

attribute [local instance] torusAction

/-- The generators of `ℤ/2 × ℤ/2` and their sum act on the torus by the screw motions. -/
theorem vadd_torus (x : EuclideanSpace ℝ (Fin 3)) :
    ((1, 0) : ZMod 2 × ZMod 2) +ᵥ FlatTorus.proj x = FlatTorus.proj (screw 0 x) ∧
      ((0, 1) : ZMod 2 × ZMod 2) +ᵥ FlatTorus.proj x = FlatTorus.proj (screw 1 x) ∧
      ((1, 1) : ZMod 2 × ZMod 2) +ᵥ FlatTorus.proj x = FlatTorus.proj (screw 2 x) :=
  vadd_proj x

/-- The group `ℤ/2 × ℤ/2` acts freely on the torus. -/
theorem vadd_ne (g : ZMod 2 × ZMod 2) (hg : g ≠ 0) (q : FlatTorus 3) : g +ᵥ q ≠ q := fun h =>
  hg (isCancelVAdd_iff_eq_zero_of_vadd_eq.1 isCancelVAdd g q h)

end Published2.HantzscheWendtSanity
