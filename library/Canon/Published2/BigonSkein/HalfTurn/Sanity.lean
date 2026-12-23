/-
Tests for the half turn of the stated skein algebra of the bigon.
-/
import Canon.Published2.BigonSkein.HalfTurn
import Canon.Published2.BigonSkein.CoordinateRing.Sanity
import Canon.Published2.StatedSkein.Functoriality.Sanity

/-!
# Tests for the half turn of the bigon

* Values: the class of a stated tangle goes to the class of the tangle turned around; the arcs
  from edge to edge exchange the states of their two ends.
* Structure: the half turn is an involution, it reverses the comultiplication, and under the
  isomorphism with `O_{q²}(SL(2))` it fixes `a` and `d` and exchanges `b` and `c`.
* What fails: over a non-trivial ring the half turn is not the identity.
-/

namespace Published2.BigonSkein.HalfTurnTest

open QuantumGroup Skein Skein.Bigon

open scoped TensorProduct

section

variable (R : Type*) [CommRing R] (r : Rˣ)

/-- The class of a stated tangle goes to the class of the tangle turned around. -/
theorem halfTurn_mk (T T' : StatedSurfaceTangle _ _)
    (h₁ : T'.1.1 = Prod.map rotate id '' T.1.1)
    (h₂ : ∀ l, T'.1.2 l = Prod.map rotate id '' T.1.2 l) :
    halfTurn R r (Skein.StatedSkein.mk Bigon.orientation R r T) =
      Skein.StatedSkein.mk Bigon.orientation R r T' :=
  StatedSkein.FunctorialitySanity.map_mk R r isEdgeEmbedding_rotate T T' h₁ h₂

/-- The half turn exchanges the two states of a single arc from edge to edge. -/
theorem halfTurn_arcs_single (s t : ℤˣ) :
    halfTurn R r (arcs R r ![s] ![t]) = arcs R r ![t] ![s] :=
  StatedSkein.FunctorialitySanity.map_rotate_arcs R r s t

/-- The half turn exchanges the states of `n` parallel arcs at the left edge and at the right
edge. -/
theorem halfTurn_arcs {n : ℕ} (η μ : Fin n → ℤˣ) :
    halfTurn R r (arcs R r η μ) = arcs R r μ η := by
  have h : ∀ j, halfTurn R r (alpha R r (η j) (μ j)) = alpha R r (μ j) (η j) := fun j => by
    rw [BigonGeneratorTest.alpha_eq_arcs, BigonGeneratorTest.alpha_eq_arcs, halfTurn_arcs_single]
  rw [BigonGeneratorTest.arcs_eq_prod_alpha, BigonGeneratorTest.arcs_eq_prod_alpha,
    map_list_prod, List.map_reverse, List.map_ofFn]
  exact congrArg (fun f => (List.ofFn f).reverse.prod) (funext h)

/-- Homomorphisms from the stated skein algebra of the bigon that agree on the four single arcs
are equal. -/
theorem algHom_ext {A : Type*} [Semiring A] [Algebra R A]
    {f g : Skein.StatedSkein Bigon.orientation R r →ₐ[R] A}
    (h : ∀ s t : ℤˣ, f (arcs R r ![s] ![t]) = g (arcs R r ![s] ![t])) : f = g := by
  refine AlgHom.ext_of_adjoin_eq_top (adjoin_mk_arcs_single_eq_top R r (coordinateIso R r)
    (CoordinateRingTest.coordinateIso_arcs_single R r)) ?_
  rintro _ ⟨⟨s, t⟩, rfl⟩
  exact h s t

/-- **The half turn is an involution.** -/
theorem halfTurn_halfTurn (x : Skein.StatedSkein Bigon.orientation R r) :
    halfTurn R r (halfTurn R r x) = x := by
  refine DFunLike.congr_fun (f := (halfTurn R r).comp (halfTurn R r)) (g := AlgHom.id R _)
    (algHom_ext R r fun s t => ?_) x
  rw [AlgHom.comp_apply, halfTurn_arcs_single, halfTurn_arcs_single, AlgHom.id_apply]

/-- **On the quantum coordinate ring** the half turn fixes `a` and `d` and exchanges `b` and
`c`. -/
theorem coordinateIso_halfTurn :
    coordinateIso R r (halfTurn R r ((coordinateIso R r).symm OqSL2.a)) = OqSL2.a ∧
      coordinateIso R r (halfTurn R r ((coordinateIso R r).symm OqSL2.b)) = OqSL2.c ∧
      coordinateIso R r (halfTurn R r ((coordinateIso R r).symm OqSL2.c)) = OqSL2.b ∧
      coordinateIso R r (halfTurn R r ((coordinateIso R r).symm OqSL2.d)) = OqSL2.d := by
  obtain ⟨ha, hb, hc, hd⟩ := CoordinateRingTest.coordinateIso_arcs_single R r
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← ha, AlgEquiv.symm_apply_apply, halfTurn_arcs_single]
  · rw [← hb, AlgEquiv.symm_apply_apply, halfTurn_arcs_single, hc]
  · rw [← hc, AlgEquiv.symm_apply_apply, halfTurn_arcs_single, hb]
  · rw [← hd, AlgEquiv.symm_apply_apply, halfTurn_arcs_single]

/-- **The half turn reverses the comultiplication**, as it exchanges the two halves into which the
middle line cuts the bigon. -/
theorem comultiplication_halfTurn (Δ : Skein.StatedSkein Bigon.orientation R r →ₐ[R]
      Skein.StatedSkein Bigon.orientation R r ⊗[R] Skein.StatedSkein Bigon.orientation R r)
    (hΔ : IsComultiplication R r Δ) (x : Skein.StatedSkein Bigon.orientation R r) :
    Δ (halfTurn R r x) = Algebra.TensorProduct.comm R _ _
      (Algebra.TensorProduct.map (halfTurn R r) (halfTurn R r) (Δ x)) := by
  refine DFunLike.congr_fun (f := Δ.comp (halfTurn R r))
    (g := ((Algebra.TensorProduct.comm R _ _).toAlgHom.comp
      (Algebra.TensorProduct.map (halfTurn R r) (halfTurn R r))).comp Δ)
    (algHom_ext R r fun s t => ?_) x
  simp only [AlgHom.comp_apply, halfTurn_arcs_single, hΔ.apply_arcs_single, map_add,
    Algebra.TensorProduct.map_tmul]
  rfl

/-- What fails: over a non-trivial ring the half turn is not the identity. -/
theorem halfTurn_ne_id [Nontrivial R] :
    halfTurn R r ≠ AlgHom.id R (Skein.StatedSkein Bigon.orientation R r) := fun h => by
  have h1 := DFunLike.congr_fun h (arcs R r ![1] ![-1])
  rw [halfTurn_arcs_single, AlgHom.id_apply, ← BigonGeneratorTest.alpha_eq_arcs,
    ← BigonGeneratorTest.alpha_eq_arcs] at h1
  exact BigonGeneratorTest.alpha_pos_neg_ne_alpha_neg_pos R r h1.symm

end

/-- Over the integers, with `r = 1`: the arc with the states `(+, -)` goes to the arc with the
states `(-, +)`. -/
theorem halfTurn_int :
    halfTurn ℤ 1 (arcs ℤ 1 ![1] ![-1]) = arcs ℤ 1 ![-1] ![1] :=
  halfTurn_arcs_single ℤ 1 1 (-1)

end Published2.BigonSkein.HalfTurnTest
