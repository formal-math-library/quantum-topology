/-
Tests of the homomorphism to the group of a Dehn filling.
-/
import Canon.Published3.Seifert.DehnFilling
import Mathlib.Data.Fin.VecNotation

/-!
# The group of a Dehn filling, tested

The generators keep their names, and the group of the filling is the quotient of the group of the
space with boundary by the relations of the solid tori.  A filling of the exterior of a trefoil
gives the trivial group of the three-sphere.
-/

namespace Published3.DehnFillingSanity

open Published3.Seifert BorderedGroup

variable {o : Bool} {g n r : ℕ} {p : Fin r → ℕ × ℤ}
  {q : Fin n → ℕ × ℤ}

/-- The generators keep their names in the filling, and the curves `x_j ^ α'_j h ^ β'_j` bound
discs. -/
theorem toFilling_of : (∀ x, toFilling p q (PresentedGroup.of x : BorderedGroup o g n p) =
    PresentedGroup.of x) ∧ ∀ j, toFilling p q
      (boundaryLoop j ^ (q j).1 * fibre ^ (q j).2 : BorderedGroup o g n p) = 1 := by
  have h (x) : toFilling p q (PresentedGroup.of x : BorderedGroup o g n p) = PresentedGroup.of x :=
    PresentedGroup.toGroup.of _
  refine ⟨h, fun j => ?_⟩
  have h1 := PresentedGroup.one_of_mem (rels := seifertRelators o g 0 (Fin.append p q))
    (Or.inr (Or.inr ⟨Fin.natAdd r j, rfl⟩))
  beta_reduce at h1
  rw [Fin.append_right, map_mul, map_pow, map_zpow] at h1
  rw [map_mul, map_pow, map_zpow, fibre, boundaryLoop, h, h]
  exact h1

/-- **The group of a Dehn filling** is the quotient of the group of the space with boundary by the
relations `x_j ^ α'_j h ^ β'_j = 1`: a homomorphism that respects these factors through it. -/
theorem existsUnique_comp_toFilling {G : Type*} [Group G] (f : BorderedGroup o g n p →* G)
    (hf : ∀ j, f (boundaryLoop j ^ (q j).1 * fibre ^ (q j).2) = 1) :
    ∃! F : SeifertGroup o g 0 (Fin.append p q) →* G, F.comp (toFilling p q) = f := by
  have hl : FreeGroup.lift (fun x => f (PresentedGroup.of x)) =
      f.comp (PresentedGroup.mk (borderedRelators o g n p)) :=
    FreeGroup.ext_hom _ _ fun _ => FreeGroup.lift_apply_of
  have hb : ∀ w ∈ borderedRelators o g n p,
      FreeGroup.lift (fun x => f (PresentedGroup.of x)) w = 1 :=
    fun w hw => by rw [hl, MonoidHom.comp_apply, PresentedGroup.one_of_mem hw, map_one]
  have hr : ∀ w ∈ seifertRelators o g 0 (Fin.append p q),
      FreeGroup.lift (fun x => f (PresentedGroup.of x)) w = 1 := by
    rintro w (rfl | ⟨x, rfl⟩ | ⟨i, rfl⟩)
    · simpa using hb _ (Or.inl rfl)
    · exact hb _ (Or.inr (Or.inl ⟨x, rfl⟩))
    · refine Fin.addCases (fun i => ?_) (fun j => ?_) i
      · simpa using hb _ (Or.inr (Or.inr ⟨i, rfl⟩))
      · have h := hf j
        rw [map_mul, map_pow, map_zpow] at h
        simpa [boundaryLoop, fibre] using h
  refine ⟨PresentedGroup.toGroup hr, PresentedGroup.ext fun x => ?_, fun F hF =>
    PresentedGroup.ext fun x => ?_⟩
  · rw [MonoidHom.comp_apply, toFilling_of.1, PresentedGroup.toGroup.of]
  · rw [PresentedGroup.toGroup.of, ← hF, MonoidHom.comp_apply, toFilling_of.1]

/-- **The exterior of a trefoil**: over a disc with cone points of orders `2` and `3`, the filling
that gives the three-sphere kills every element. -/
theorem toFilling_trefoil (x : BorderedGroup true 0 1 ![(2, 1), (3, 1)]) :
    toFilling ![(2, 1), (3, 1)] ![(1, -1)] x = 1 := by
  have h4 := (toFilling_of (o := true) (g := 0) (p := ![((2 : ℕ), (1 : ℤ)), (3, 1)])
    (q := ![((1 : ℕ), (-1 : ℤ))])).2 0
  set F := toFilling (orientable := true) (g := 0) ![((2 : ℕ), (1 : ℤ)), (3, 1)]
    ![((1 : ℕ), (-1 : ℤ))]
  set r := borderedRelators true 0 1 ![((2 : ℕ), (1 : ℤ)), (3, 1)]
  set a : BorderedGroup true 0 1 ![(2, 1), (3, 1)] := PresentedGroup.of (some (.a 0)) with ha
  set b : BorderedGroup true 0 1 ![(2, 1), (3, 1)] := PresentedGroup.of (some (.a 1))
  have h1 : a ^ 2 * fibre ^ (1 : ℤ) = 1 :=
    PresentedGroup.one_of_mem (rels := r) (Or.inr (Or.inr ⟨0, rfl⟩))
  have h2 : b ^ 3 * fibre ^ (1 : ℤ) = 1 :=
    PresentedGroup.one_of_mem (rels := r) (Or.inr (Or.inr ⟨1, rfl⟩))
  have h3 : a * (b * boundaryLoop 0) = 1 := by
    have h := PresentedGroup.one_of_mem (rels := r) (Or.inl rfl)
    simp only [orbifoldWord, List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one,
      map_mul, FreeGroup.map.of] at h
    exact h
  have h5 : F (boundaryLoop 0) = F fibre := by simpa [mul_inv_eq_one] using h4
  have h6 := congrArg F h1
  have h7 := congrArg F h2
  have h8 := congrArg F h3
  simp only [map_mul, map_pow, map_one, zpow_one, h5] at h6 h7 h8
  have hb : Commute (F b) (F fibre) := by
    rw [eq_inv_of_mul_eq_one_right h7]
    exact ((Commute.refl _).pow_right 3).inv_right
  have h9 : F b = 1 := by
    rw [eq_inv_of_mul_eq_one_left h8, inv_pow, inv_mul_eq_one, hb.mul_pow, pow_two (F fibre),
      ← mul_assoc, mul_eq_right] at h6
    rwa [pow_succ', mul_assoc, h6, mul_one] at h7
  have h10 : F fibre = 1 := by simpa [h9] using h7
  have h11 : F a = 1 := by simpa [h9, h10] using h8
  suffices h : F = 1 by rw [h, MonoidHom.one_apply]
  refine PresentedGroup.ext fun x => ?_
  rcases x with _ | i | j | j
  · exact h10
  · match i with
    | 0 => exact h11
    | 1 => exact h9
    | 2 => exact h5.trans h10
  · exact j.elim0
  · exact j.elim0

end Published3.DehnFillingSanity
