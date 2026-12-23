/-
Tests for the value of beads on closed curves.
-/
import Canon.Hennings.GraphicalCalculus
import Canon.Published2.ClosedBeads
import Mathlib.Data.List.GetD

/-!
# Tests for the value of beads on closed curves

The value on a choice of beads, the independence of the base points for a trace, two beads on one
curve and on two curves, the bead sum of a Gauss code in the Hennings algorithm, and the scalar
`τ(L, σ)` of a link diagram as the value of the beads that its crossings leave on the components.
-/

namespace Published2.ClosedBeads.Sanity

open TensorProduct

section Basic

variable {k H C : Type*} [CommSemiring k] [Semiring H] [Algebra k H] [Fintype C] {n : C → ℕ}

/-- The value of one bead at each place. -/
theorem value_tprod (φ : H →ₗ[k] k) (x : (Σ c : C, Fin (n c)) → H) :
    value φ (PiTensorProduct.tprod k x) = ∏ c, φ (List.ofFn fun j => x ⟨c, j⟩).prod := by
  simp [value]
  rfl

/-- For a trace the base points do not matter. -/
theorem value_eq_of_isRotated {φ : H →ₗ[k] k} (hφ : ∀ x y, φ (x * y) = φ (y * x))
    {x y : (Σ c : C, Fin (n c)) → H}
    (h : ∀ c, (List.ofFn fun j => x ⟨c, j⟩) ~r List.ofFn fun j => y ⟨c, j⟩) :
    value φ (PiTensorProduct.tprod k x) = value φ (PiTensorProduct.tprod k y) := by
  rw [value_tprod, value_tprod]
  refine Finset.prod_congr rfl fun c _ => ?_
  obtain ⟨m, hm⟩ := h c
  rw [← hm, List.rotate_eq_drop_append_take_mod, List.prod_append, hφ, ← List.prod_append,
    List.take_append_drop]

/-- Curves without beads have the value of the unit. -/
theorem value_of_isEmpty (φ : H →ₗ[k] k) (x : (Σ _ : C, Fin 0) → H) :
    value (n := fun _ => 0) φ (PiTensorProduct.tprod k x) = φ 1 ^ Fintype.card C := by
  simp [value_tprod]

end Basic

/-- Two beads `a` and `b` on one curve have the value `φ (a * b)`, on two curves `φ a * φ b`. -/
theorem value_two {k H : Type*} [CommSemiring k] [Semiring H] [Algebra k H] (φ : H →ₗ[k] k)
    (a b : H) :
    value (C := Unit) (n := fun _ => 2) φ (PiTensorProduct.tprod k fun i => ![a, b] i.2) =
        φ (a * b) ∧
      value (C := Fin 2) (n := fun _ => 1) φ (PiTensorProduct.tprod k fun i => ![a, b] i.1) =
        φ a * φ b := by
  simp [value_tprod, Fin.prod_univ_two]

/-- The sum of the products of the beads of a rotational Gauss code in the Hennings algorithm is the
value of a sum of beads on the components. -/
theorem bracket_eq_value {k H ι : Type*} [CommRing k] [Ring H] [HopfAlgebra k H] [Fintype ι]
    (lam : H →ₗ[k] k) (G : Hˣ) (s t : ι → H) {m n : ℕ} (pos : Fin m → Bool) (W : Fin n → ℤ)
    (code : Fin n → List (Fin m × Bool × ℤ)) :
    Hennings.bracket lam G s t pos W code =
      value (n := fun i => (code i).length + 1) lam
        (∑ f : Fin m → ι, PiTensorProduct.tprod k fun p => (((G ^ (1 - W p.1) : Hˣ) : H) ::
          (code p.1).reverse.map (Hennings.bead k G s t pos f)).getD p.2 1) := by
  rw [map_sum]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [value_tprod]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Hennings.word, ← List.prod_cons]
  congr 2
  refine List.ext_getElem (by simp) fun j h₁ h₂ => ?_
  rw [List.getElem_ofFn]
  exact (List.getD_eq_getElem _ _ h₁).symm

/-- The scalar `τ(L, σ)` of a link diagram is the value of the beads that the crossings and the
framing leave on its components, summed over the terms of the R-matrices. -/
theorem graphicalValue_eq_value {k H ι : Type*} [CommRing k] [Ring H] [HopfAlgebra k H] [Fintype ι]
    (σ : H →ₗ[k] k) (κ : Hˣ) (s t : ι → H) (w : List (List Diagram.Elementary))
    (gs : List (ℕ × Bool × ℕ))
    (hκ : ∃ v : H, Hopf.IsRibbonElement k (∑ j, s j ⊗ₜ[k] t j) v ∧
      (κ : H) = Hopf.balancingElement k (∑ j, s j ⊗ₜ[k] t j) v)
    (hH : Hopf.IsUnimodular k H) (hσ : Hopf.IsLeftIntegralOn k σ)
    (hgs : Hennings.closureBracket.IsBasePoints w gs) :
    Hennings.graphicalValue σ κ s t w gs =
      value (n := fun i : Fin gs.length =>
          (Diagram.Sliced.passages w (Diagram.Sliced.cross (gs.get i))).length + 1) σ
        (∑ f : Fin ((Diagram.Sliced.dartEnds w).length / 4) → ι, PiTensorProduct.tprod k fun p =>
          (((κ ^ (Diagram.Sliced.whitneyDegree w (Diagram.Sliced.cross (gs.get p.1)) - 1) : Hˣ) :
            H) :: (Diagram.Sliced.passages w (Diagram.Sliced.cross (gs.get p.1))).reverse.map
              (Hennings.graphicalValue.letter k κ s t w f)).getD p.2 1) := by
  rw [Hennings.graphicalValue, if_pos ⟨hκ, hH, hσ, hgs⟩, map_sum]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [value_tprod]
  conv_lhs => rw [← List.ofFn_get gs, List.map_ofFn, List.prod_ofFn]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Function.comp_apply, ← List.prod_cons]
  congr 2
  refine List.ext_getElem (by simp) fun j h₁ h₂ => ?_
  rw [List.getElem_ofFn]
  exact (List.getD_eq_getElem _ _ h₁).symm

end Published2.ClosedBeads.Sanity
