import Canon.Other.Proofs.Lemmas.Skein.Positivity.EssentialLoops
import Canon.Other.Proofs.Lemmas.Skein.Positivity.Induction
import Canon.Other.Proofs.Lemmas.Skein.Positivity.SpiralUnion
import Canon.Other.Proofs.Skein.Marked.Lamination

/-!
# Products of bracelets

A product of two bracelets is the class of one diagram, a union in general position of arcs and
of loops wound as often as their weights say. This diagram has no null segment, as the loops of
laminations are not null-homotopic.

## Main results

* `Canon.MarkedSurface.IntegerLamination.bracelet_mul_bracelet_mem_closure`.
-/

noncomputable section

open Set Polynomial

namespace Canon.MarkedSurface.IntegerLamination

variable {S : MarkedSurface}

/-- **Products of bracelets are sums of bracelets**, if the bracelets form a basis. -/
theorem bracelet_mul_bracelet_mem_closure
    (b : Module.Basis (Quot (IntegerLamination.IsIsotopic (S := S))) ℤ (ClassicalSkeinAlgebra S))
    (hb : ∀ μ, b (Quot.mk _ μ) = μ.bracelet)
    (μ ν : IntegerLamination S) :
    μ.bracelet * ν.bracelet ∈
      AddSubmonoid.closure (range (IntegerLamination.bracelet (S := S))) := by
  classical
  -- one entry for each loop and for each copy of an arc
  let lam : Bool → IntegerLamination S := fun b => bif b then μ else ν
  let copies : (Σ b, Fin (lam b).numCurves) → ℕ := fun x =>
    bif (lam x.1).isArc x.2 then (lam x.1).weight x.2 else 1
  let mult : (Σ b, Fin (lam b).numCurves) → ℕ := fun x =>
    bif (lam x.1).isArc x.2 then 1 else (lam x.1).weight x.2
  set ι := Σ x : (Σ b, Fin (lam b).numCurves), Fin (copies x)
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  obtain ⟨U, -, -, hU, -, hnn⟩ := CurveDiagram.exists_spiralUnion
    (fun j => (lam (e j).1.1).toCurveDiagram)
    (fun j => (e j).1.2)
    (fun j p q s hs t ht he => ⟨Subsingleton.elim (α := Fin 1) p q,
      ((lam (e j).1.1).isIrreducible.1 _ _ s hs t ht he).2⟩)
    (fun j => mult (e j).1) (fun j => by
      simp only [mult]; cases (lam (e j).1.1).isArc (e j).1.2
      · exact (lam (e j).1.1).weight_pos _
      · exact one_pos)
    fun j hj => by simp only [mult]; rw [hj]; rfl
  have hmem := CurveDiagram.mk_mem_closure_of_hasNoNullSegment U
    (hnn fun j hj => not_isNullSegment_of_basis b hb _ _ hj)
  suffices h : ClassicalSkeinAlgebra.mk U = μ.bracelet * ν.bracelet by rwa [← h]
  rw [hU, Fintype.prod_equiv e _
    (fun y : ι => aeval (ClassicalSkeinAlgebra.mk ((lam y.1.1).single y.1.2))
      (Chebyshev.C ℤ (mult y.1))) fun _ => rfl, Fintype.prod_sigma, Fintype.prod_sigma,
    Fintype.prod_bool]
  have key : ∀ b, ∏ i, ∏ _j : Fin (copies ⟨b, i⟩),
      aeval (ClassicalSkeinAlgebra.mk ((lam b).single i)) (Chebyshev.C ℤ (mult ⟨b, i⟩)) =
      (lam b).bracelet := fun b => by
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← map_pow]
    simp only [copies, mult]
    cases (lam b).isArc i <;> simp
  exact congrArg₂ (· * ·) (key true) (key false)

end Canon.MarkedSurface.IntegerLamination
