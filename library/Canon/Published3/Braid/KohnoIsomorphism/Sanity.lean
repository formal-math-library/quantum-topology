/-
Tests of Kohno's isomorphism.
-/
import Canon.ChordDiagram.DrinfeldKohno.Sanity
import Canon.GroupTheory.LowerCentralGraded.Sanity
import Canon.Lemmas.Braid.Magnus.LowerCentralGraded
import Canon.Lemmas.Links3.Braid.DrinfeldKohnoScaling
import Canon.Published3.Braid.KohnoIsomorphism

/-!
# Tests of Kohno's isomorphism

* There is exactly one Kohno isomorphism, and it respects the degrees.
* In degree one the coefficients of the class of a pure braid add up to half its exponent sum.
* On three strands the commutator of two of the braids `A_ij` has the bracket of their generators as
  its class, which does not vanish, so that the commutator does not lie in the third term.
* Followed by the automorphism that changes the signs of the generators, Kohno's isomorphism is no
  longer one.
-/

namespace Published3.KohnoIsomorphismSanity

open Braid ChordDiagram Group Group.LowerCentralGraded
open scoped commutatorElement

variable {F : Type*} [Field F] [CharZero F] {n : ℕ}

/-- There is a Kohno isomorphism, and it respects the degrees. -/
theorem exists_isKohnoIsomorphism (F : Type*) [Field F] [CharZero F] (n : ℕ) :
    ∃ φ : LowerCentralGraded F (PureBraidGroup n) ≃ₗ⁅F⁆ DrinfeldKohnoLieAlgebra F n,
      IsKohnoIsomorphism φ ∧ ∀ k : ℕ+, (degreePart F (PureBraidGroup n) k).map
        φ.toLieHom.toLinearMap = DrinfeldKohnoLieAlgebra.gradedPart F n k := by
  obtain ⟨e, h1, h2⟩ := exists_lieEquiv_lowerCentralGradedAux F (n := n)
  refine ⟨e.symm, fun i j h => ?_, fun k => ?_⟩
  · exact (congrArg e.symm (h2 i j h)).symm.trans (e.symm_apply_apply _)
  · rw [← h1 k, ← Submodule.map_comp]
    convert Submodule.map_id _
    exact LinearMap.ext fun x => e.symm_apply_apply x

/-- There is at most one Kohno isomorphism. -/
theorem isKohnoIsomorphism_unique
    {φ ψ : LowerCentralGraded F (PureBraidGroup n) ≃ₗ⁅F⁆ DrinfeldKohnoLieAlgebra F n}
    (hφ : IsKohnoIsomorphism φ) (hψ : IsKohnoIsomorphism ψ) : φ = ψ := by
  have h : φ.symm.toLieHom = ψ.symm.toLieHom := DrinfeldKohnoLieAlgebra.lieHom_ext F fun i j h => by
    change φ.symm _ = ψ.symm _
    rw [← hφ i j h, φ.symm_apply_apply, hφ i j h, ← hψ i j h, ψ.symm_apply_apply]
  refine LieEquiv.ext fun x => ?_
  have h1 := LieHom.congr_fun h (φ x)
  change φ.symm (φ x) = ψ.symm (φ x) at h1
  rw [φ.symm_apply_apply] at h1
  rw [h1, ψ.apply_symm_apply, ← h1]

section Weight

attribute [local instance 100] LieRing.ofAssociativeRing

/-- The class of a pure braid in degree one: for the linear form with the value `1` at every
generator, twice the value at the class is the exponent sum of the braid. -/
theorem exists_weight (F : Type*) [Field F] [CharZero F] (n : ℕ) :
    ∃ w : DrinfeldKohnoLieAlgebra F n →ₗ[F] F,
      (∀ (i j : Fin n) (h : i ≠ j), w (DrinfeldKohnoLieAlgebra.gen F i j h) = 1) ∧
      ∀ φ : LowerCentralGraded F (PureBraidGroup n) ≃ₗ⁅F⁆ DrinfeldKohnoLieAlgebra F n,
        IsKohnoIsomorphism φ → ∀ g : PureBraidGroup n,
          2 * w (φ (classOf F 1 g (Subgroup.mem_top g))) =
            (Multiplicative.toAdd (BraidGroup.exponentSum n g) : ℤ) := by
  obtain ⟨w, hw⟩ := DrinfeldKohnoLieAlgebra.exists_lieHom F (fun _ _ : Fin n => (1 : F))
    (fun _ _ _ => rfl) (fun _ _ _ _ _ _ _ _ _ _ => LieRing.of_associative_ring_bracket _ _ |>.trans
      (by ring)) (fun _ _ _ _ _ _ => LieRing.of_associative_ring_bracket _ _ |>.trans (by ring))
  refine ⟨w.toLinearMap, hw, fun φ hφ g => ?_⟩
  let f : PureBraidGroup n →* Multiplicative F := MonoidHom.mk'
    (fun g => Multiplicative.ofAdd (2 * w (φ (classOf F 1 g (Subgroup.mem_top g))))) fun g h => by
      rw [← ofAdd_add, ← mul_add, ← map_add, ← map_add]
      exact congrArg (fun x => Multiplicative.ofAdd (2 * w (φ x)))
        (cls_mul F (k := 1) ⟨g, Subgroup.mem_top g⟩ ⟨h, Subgroup.mem_top h⟩)
  let f' : PureBraidGroup n →* Multiplicative F := (AddMonoidHom.toMultiplicative
    (Int.castAddHom F)).comp ((BraidGroup.exponentSum n).comp (PureBraidGroup n).subtype)
  have h : f = f' := MonoidHom.eq_of_eqOn_dense (closure_pureA n) (by
    rintro _ ⟨s, t, hst, rfl⟩
    refine congrArg Multiplicative.ofAdd (((congrArg (2 * w ·) (hφ s t hst.ne)).trans ?_))
    rw [hw]
    change _ = ((Multiplicative.toAdd (BraidGroup.exponentSum n (PureBraidGroup.A s t)) : ℤ) : F)
    rw [PureBraidGroup.exponentSum_A hst.ne]
    norm_num)
  exact congrArg Multiplicative.toAdd (DFunLike.congr_fun h g)

end Weight

/-- On three strands the commutator of the braids `A_01` and `A_02` has the class `⁅t_01, t_02⁆`. -/
theorem map_classOf_commutator
    {φ : LowerCentralGraded ℚ (PureBraidGroup 3) ≃ₗ⁅ℚ⁆ DrinfeldKohnoLieAlgebra ℚ 3}
    (hφ : IsKohnoIsomorphism φ) (h : ⁅pureA (0 : Fin 3) 1, pureA (0 : Fin 3) 2⁆ ∈
      (⊤ : Subgroup (PureBraidGroup 3)).lowerCentralSeries 1) :
    φ (classOf ℚ 2 ⁅pureA (0 : Fin 3) 1, pureA (0 : Fin 3) 2⁆ h) =
      ⁅DrinfeldKohnoLieAlgebra.gen ℚ (0 : Fin 3) 1 (by decide),
        DrinfeldKohnoLieAlgebra.gen ℚ (0 : Fin 3) 2 (by decide)⁆ := by
  rw [← hφ, ← hφ, ← LieEquiv.map_lie]
  exact congrArg φ (Sanity.lie_classOf ℚ 1 1 ⟨pureA (0 : Fin 3) 1, Subgroup.mem_top _⟩
    ⟨pureA (0 : Fin 3) 2, Subgroup.mem_top _⟩).symm

/-- The commutator of `A_01` and `A_02` does not lie in the third term of the lower central
series. -/
theorem commutator_notMem_lowerCentralSeries_two :
    ⁅pureA (0 : Fin 3) 1, pureA (0 : Fin 3) 2⁆ ∉
      (⊤ : Subgroup (PureBraidGroup 3)).lowerCentralSeries 2 := by
  intro h
  obtain ⟨φ, hφ, -⟩ := exists_isKohnoIsomorphism ℚ 3
  have h1 := Subgroup.lowerCentralSeries_antitone _ (Nat.le_succ 1) h
  exact DrinfeldKohnoLieAlgebra.Sanity.lie_gen_gen_ne_zero ((map_classOf_commutator hφ h1).symm.trans
    ((congrArg φ (cls_eq_zero ℚ (k := 2) (g := ⟨_, h1⟩) h)).trans (map_zero φ)))

/-- Followed by the automorphism that changes the signs of the generators, Kohno's isomorphism is no
longer one. -/
theorem not_isKohnoIsomorphism_neg
    {φ : LowerCentralGraded ℚ (PureBraidGroup 2) ≃ₗ⁅ℚ⁆ DrinfeldKohnoLieAlgebra ℚ 2}
    (hφ : IsKohnoIsomorphism φ) {σ : DrinfeldKohnoLieAlgebra ℚ 2 ≃ₗ⁅ℚ⁆ DrinfeldKohnoLieAlgebra ℚ 2}
    (hσ : ∀ (i j : Fin 2) (h : i ≠ j), σ (DrinfeldKohnoLieAlgebra.gen ℚ i j h) =
      -DrinfeldKohnoLieAlgebra.gen ℚ i j h) : ¬ IsKohnoIsomorphism (φ.trans σ) := by
  intro h
  have h1 := (h 0 1 (by decide)).symm.trans ((congrArg σ (hφ 0 1 (by decide))).trans (hσ 0 1 _))
  have h2 := (DrinfeldKohnoLieAlgebra.Sanity.linearIndependent_genChord ℚ 2).ne_zero
    (Chord.mk 0 1 (by decide))
  rw [← add_eq_zero_iff_eq_neg, ← two_smul ℚ] at h1
  exact h2 ((smul_eq_zero.1 h1).resolve_left two_ne_zero)

end Published3.KohnoIsomorphismSanity
