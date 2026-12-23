/-
Tests for the isomorphism from the stated skein algebra of the bigon onto the quantum coordinate
ring.
-/
import Canon.Published2.BigonSkein.CoordinateRing
import Canon.Skein.BigonGenerator.Sanity
import Canon.Lemmas.Skein.BigonComultiplication
import Canon.Lemmas.Skein.BigonRotation

/-!
# Tests for the isomorphism of the bigon with `O_{q²}(SL(2))`

* Values: the four arcs go to the entries of the quantum matrix, `n` parallel arcs to the product
  of the entries of their states, the upper factor first, and the canonical basis of the bigon to
  Kashiwara's canonical basis.
* Structure: the isomorphism carries the comultiplication of the bigon, the cut along its middle
  line, to the comultiplication of `O_{q²}(SL(2))`, and the half turn of the bigon to the
  involution that exchanges `b` and `c`.
* Over the integers with `r = 1`, and over the field with two elements with `r = 1`, where the
  stated skein algebra is commutative.
* What fails: over a non-trivial ring the arc with the states `(+, -)` does not go to `c`.
-/

namespace Published2.BigonSkein.CoordinateRingTest

open QuantumGroup Skein Skein.Bigon

open scoped TensorProduct

section

variable (R : Type*) [CommRing R] (r : Rˣ)

/-- The four arcs go to the four entries of the quantum matrix. -/
theorem coordinateIso_arcs_single :
    coordinateIso R r (arcs R r ![1] ![1]) = OqSL2.a ∧
      coordinateIso R r (arcs R r ![1] ![-1]) = OqSL2.b ∧
        coordinateIso R r (arcs R r ![-1] ![1]) = OqSL2.c ∧
          coordinateIso R r (arcs R r ![-1] ![-1]) = OqSL2.d :=
  (existsUnique_coordinateIso R r).choose_spec.1

/-- **Link with the library**: the generator `α^{st}` goes to the entry in the row of `s` and the
column of `t`, where `+` stands for the first row or column. -/
theorem coordinateIso_alpha (s t : ℤˣ) :
    coordinateIso R r (alpha R r s t) =
      OqSL2.gen (if s = 1 then 0 else 1) (if t = 1 then 0 else 1) := by
  obtain ⟨ha, hb, hc, hd⟩ := coordinateIso_arcs_single R r
  have h : (-1 : ℤˣ) ≠ 1 := by decide
  rw [BigonGeneratorTest.alpha_eq_arcs]
  rcases Int.units_eq_one_or s with rfl | rfl <;> rcases Int.units_eq_one_or t with rfl | rfl
  · rw [ha, if_pos rfl]; rfl
  · rw [hb, if_pos rfl, if_neg h]; rfl
  · rw [hc, if_pos rfl, if_neg h]; rfl
  · rw [hd, if_neg h]; rfl

/-- An algebra homomorphism with these four values is the isomorphism. -/
theorem eq_coordinateIso (ψ : StatedSkein orientation R r →ₐ[R] OqSL2 R (r ^ 4))
    (h : ψ (arcs R r ![1] ![1]) = OqSL2.a ∧ ψ (arcs R r ![1] ![-1]) = OqSL2.b ∧
      ψ (arcs R r ![-1] ![1]) = OqSL2.c ∧ ψ (arcs R r ![-1] ![-1]) = OqSL2.d) :
    ψ = coordinateIso R r := by
  have h' := coordinateIso_arcs_single R r
  refine AlgHom.ext_of_adjoin_eq_top (adjoin_mk_arcs_single_eq_top R r (coordinateIso R r) h') ?_
  rintro _ ⟨⟨s, t⟩, rfl⟩
  rcases Int.units_eq_one_or s with rfl | rfl <;> rcases Int.units_eq_one_or t with rfl | rfl
  · exact h.1.trans h'.1.symm
  · exact h.2.1.trans h'.2.1.symm
  · exact h.2.2.1.trans h'.2.2.1.symm
  · exact h.2.2.2.trans h'.2.2.2.symm

/-- `n` parallel arcs go to the product of the entries of their states, the upper arc first. -/
theorem coordinateIso_arcs {n : ℕ} (η μ : Fin n → ℤˣ) :
    coordinateIso R r (arcs R r η μ) = (List.ofFn fun j =>
      OqSL2.gen (if η j = 1 then 0 else 1) (if μ j = 1 then 0 else 1)).reverse.prod := by
  have h : (⇑(coordinateIso R r) ∘ fun j => alpha R r (η j) (μ j)) = fun j =>
      OqSL2.gen (if η j = 1 then 0 else 1) (if μ j = 1 then 0 else 1) :=
    funext fun j => coordinateIso_alpha R r (η j) (μ j)
  rw [BigonGeneratorTest.arcs_eq_prod_alpha, map_list_prod, List.map_reverse, List.map_ofFn, h]

/-- The canonical basis of the bigon goes onto Kashiwara's canonical basis. -/
theorem image_canonicalBasis :
    coordinateIso R r '' canonicalBasis R r = OqSL2.kashiwaraBasis R (r ^ 4) :=
  image_basis_one_eq_kashiwaraBasis R r _ (coordinateIso_arcs_single R r)

/-- **The isomorphism respects the comultiplications**: cutting the bigon along its middle line
becomes the comultiplication of `O_{q²}(SL(2))`. -/
theorem map_comultiplication (Δ : StatedSkein orientation R r →ₐ[R]
      StatedSkein orientation R r ⊗[R] StatedSkein orientation R r)
    (hΔ : IsComultiplication R r Δ) (x : StatedSkein orientation R r) :
    Algebra.TensorProduct.map (coordinateIso R r : _ →ₐ[R] OqSL2 R (r ^ 4))
        (coordinateIso R r : _ →ₐ[R] OqSL2 R (r ^ 4)) (Δ x) =
      Coalgebra.comul (R := R) (coordinateIso R r x) :=
  hΔ.map_algEquiv _ (coordinateIso_arcs_single R r) x

/-- **The half turn of the bigon** becomes an involution of `O_{q²}(SL(2))` that fixes `a` and
`d` and exchanges `b` and `c`. -/
theorem exists_halfTurn :
    ∃ ρ : StatedSkein orientation R r →ₐ[R] StatedSkein orientation R r,
      (∀ s t : ℤˣ, ρ (arcs R r ![s] ![t]) = arcs R r ![t] ![s]) ∧
        coordinateIso R r (ρ ((coordinateIso R r).symm OqSL2.a)) = OqSL2.a ∧
        coordinateIso R r (ρ ((coordinateIso R r).symm OqSL2.b)) = OqSL2.c ∧
        coordinateIso R r (ρ ((coordinateIso R r).symm OqSL2.c)) = OqSL2.b ∧
        coordinateIso R r (ρ ((coordinateIso R r).symm OqSL2.d)) = OqSL2.d := by
  obtain ⟨ρ, hρ⟩ := exists_algHom_rotate R r
  obtain ⟨ha, hb, hc, hd⟩ := coordinateIso_arcs_single R r
  refine ⟨ρ, hρ, ?_, ?_, ?_, ?_⟩
  · rw [← ha, AlgEquiv.symm_apply_apply, hρ]
  · rw [← hb, AlgEquiv.symm_apply_apply, hρ, hc]
  · rw [← hc, AlgEquiv.symm_apply_apply, hρ, hb]
  · rw [← hd, AlgEquiv.symm_apply_apply, hρ]

/-- What fails: over a non-trivial ring the arc with the states `(+, -)` does not go to `c`. -/
theorem coordinateIso_arcs_ne_c [Nontrivial R] :
    coordinateIso R r (arcs R r ![1] ![-1]) ≠ OqSL2.c := by
  rw [← (coordinateIso_arcs_single R r).2.2.1]
  intro h
  have := (coordinateIso R r).injective h
  rw [← BigonGeneratorTest.alpha_eq_arcs, ← BigonGeneratorTest.alpha_eq_arcs] at this
  exact BigonGeneratorTest.alpha_pos_neg_ne_alpha_neg_pos R r this

end

/-- Over the integers, with `r = 1`: the arc with the states `(+, -)` goes to `b`. -/
theorem coordinateIso_int_b :
    coordinateIso ℤ 1 (arcs ℤ 1 ![1] ![-1]) = OqSL2.b :=
  (coordinateIso_arcs_single ℤ 1).2.1

/-- Over the field with two elements, with `r = 1`, the entries of the quantum matrix are those of
a matrix of determinant one over a commutative ring: in the stated skein algebra the arcs commute
and `α^{++} α^{--} + α^{+-} α^{-+} = 1`. -/
theorem coordinateIso_zmod_two :
    (∀ x y : StatedSkein orientation (ZMod 2) 1, x * y = y * x) ∧
      coordinateIso (ZMod 2) 1 (alpha (ZMod 2) 1 1 1 * alpha (ZMod 2) 1 (-1) (-1) +
        alpha (ZMod 2) 1 1 (-1) * alpha (ZMod 2) 1 (-1) 1) = 1 := by
  obtain ⟨hca, hdb, hba, hdc, hbc, had, hda⟩ := BigonGeneratorTest.alpha_relations (ZMod 2) 1
  rw [one_pow, one_smul] at hca hdb hba hdc hda
  rw [one_pow, inv_one, one_smul] at had
  have h2 : ∀ z : StatedSkein orientation (ZMod 2) 1, -z = z := fun z => by
    rw [← one_smul (ZMod 2) z, ← neg_smul]
    rfl
  have had' : alpha (ZMod 2) 1 1 1 * alpha (ZMod 2) 1 (-1) (-1) =
      alpha (ZMod 2) 1 (-1) (-1) * alpha (ZMod 2) 1 1 1 := by
    rw [eq_add_of_sub_eq had, eq_add_of_sub_eq hda, hbc]
  refine ⟨fun x y => ?_, ?_⟩
  · have key : ∀ s t s' t' : ℤˣ, Commute (alpha (ZMod 2) 1 s t) (alpha (ZMod 2) 1 s' t') := by
      intro s t s' t'
      rcases Int.units_eq_one_or s with rfl | rfl <;>
        rcases Int.units_eq_one_or t with rfl | rfl <;>
        rcases Int.units_eq_one_or s' with rfl | rfl <;>
        rcases Int.units_eq_one_or t' with rfl | rfl <;>
        first
          | exact Commute.refl _
          | assumption
          | exact Eq.symm ‹_›
    have htop : ∀ z : StatedSkein orientation (ZMod 2) 1, z ∈ Algebra.adjoin (ZMod 2)
        (Set.range fun p : ℤˣ × ℤˣ => alpha (ZMod 2) 1 p.1 p.2) := fun z => by
      rw [BigonGeneratorTest.adjoin_alpha_eq_top]
      trivial
    refine Algebra.commute_of_mem_adjoin_of_forall_mem_commute (htop y) ?_
    rintro _ ⟨p, rfl⟩
    refine (Algebra.commute_of_mem_adjoin_of_forall_mem_commute (htop x) ?_).symm
    rintro _ ⟨p', rfl⟩
    exact key _ _ _ _
  · rw [sub_eq_add_neg, h2] at had
    rw [had, map_one]

end Published2.BigonSkein.CoordinateRingTest
