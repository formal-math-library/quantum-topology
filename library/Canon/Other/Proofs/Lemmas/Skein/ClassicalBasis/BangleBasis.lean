import Canon.Other.Proofs.Lemmas.Skein.ClassicalBasis.ClassicalMap

/-!
# The bangle basis

Bangles span the classical skein algebra, since crossings can be resolved. The state sum takes the
bangle of a lamination to the class of its diagram of parallel copies, which determines the
lamination up to isotopy, so the bangles are independent.
-/

noncomputable section

open Set Filter
open scoped Manifold ContDiff

namespace Canon.MarkedSurface

open CurveDiagram

variable {S : MarkedSurface}

/-- The bangle depends on the isotopy class only. -/
lemma IntegerLamination.bangle_eq_of_isIsotopic {μ ν : IntegerLamination S} (h : μ.IsIsotopic ν) :
    μ.bangle = ν.bangle :=
  classicalProduct_eq_of_isIsotopic _ h

/-- The bangles span the classical skein algebra. -/
theorem IntegerLamination.span_range_bangle (S : MarkedSurface) :
    Submodule.span ℤ (range (IntegerLamination.bangle (S := S))) = ⊤ := by
  have hS := crossingCalculus S
  refine span_range_bangle_of_resolution (fun D hD => ?_)
    fun A B hB => exists_isotopic_isInGeneralPosition A hB
  obtain ⟨x, hx⟩ := nonempty_iff_ne_empty.2 (fun h => hD (crossingPoints_eq_empty_iff.1 h))
  obtain ⟨φ, DA, DB, h, h0, -⟩ := hS.exists_resolution_at hx univ_mem
  obtain ⟨hA, hB⟩ := hS.ncard_resolution h (h0 ▸ hx)
  exact ⟨φ, DA, DB, h, by omega, by omega⟩

variable (hS₁ : ¬S.HasOncePuncturedSphereComponent)

include hS₁

/-- **The bangles form a basis of the classical skein algebra.** -/
theorem exists_basis_bangle :
    ∃ b : Module.Basis (Quot (IntegerLamination.IsIsotopic (S := S))) ℤ (ClassicalSkeinAlgebra S),
      ∀ μ, b (Quot.mk _ μ) = μ.bangle := by
  obtain ⟨Φ, hΦ⟩ := exists_linearMap_mk_eq_value hS₁
  have hinv : ∀ {B B' : CurveDiagram S}, B.IsCrossingless → B'.IsCrossingless → B.IsIsotopic B' →
      ∀ k : ℕ, (∃ f : Metric.closedBall (0 : ℂ) 1 → S.carrier, Topology.IsEmbedding f ∧
        f '' {z | ‖(z : ℂ)‖ = 1} = B.image ∧
        (f '' {z | ‖(z : ℂ)‖ < 1} ∩ S.marked).ncard = k) →
      ∃ f : Metric.closedBall (0 : ℂ) 1 → S.carrier, Topology.IsEmbedding f ∧
        f '' {z | ‖(z : ℂ)‖ = 1} = B'.image ∧
        (f '' {z | ‖(z : ℂ)‖ < 1} ∩ S.marked).ncard = k :=
    fun {_ _} hB _ h _ => exists_disc_of_isIsotopic hB h
  let v : Quot (IntegerLamination.IsIsotopic (S := S)) → ClassicalSkeinAlgebra S :=
    Quot.lift IntegerLamination.bangle fun _ _ h => IntegerLamination.bangle_eq_of_isIsotopic h
  choose G ρ hG using fun μ : IntegerLamination S => IntegerLamination.exists_isCopies μ
  have hval : ∀ μ, Φ μ.bangle = Finsupp.single (Quot.mk _ (G μ)) 1 := fun μ => by
    rw [← (hG μ).mk_eq_bangle, hΦ, value_of_isCrossingless (hG μ).isCrossingless,
      ((hG μ).isIrreducible hinv).crossinglessValue_eq]
  let κ : Quot (IntegerLamination.IsIsotopic (S := S)) → DiagramClass S :=
    fun x => Quot.mk _ (G x.out)
  have hκ : ∀ x, Φ (v x) = Finsupp.single (κ x) 1 := fun x => by
    conv_lhs => rw [← Quot.out_eq x]
    exact hval x.out
  have hinj : Function.Injective κ := fun x y h => by
    rw [← Quot.out_eq x, ← Quot.out_eq y]
    exact Quot.sound ((hG x.out).isIsotopic hinv (hG y.out) (isIsotopic_of_mk_eq h))
  have hli : LinearIndependent ℤ v := by
    refine LinearIndependent.of_comp Φ ?_
    rw [show Φ ∘ v = (fun c => Finsupp.single c (1 : ℤ)) ∘ κ from funext hκ]
    exact (Finsupp.basisSingleOne (R := ℤ) (ι := DiagramClass S)).linearIndependent.comp κ hinj
  have hrange : range v = range (IntegerLamination.bangle (S := S)) := range_quot_lift _
  exact ⟨Module.Basis.mk hli (by rw [hrange, IntegerLamination.span_range_bangle S]),
    fun μ => Module.Basis.mk_apply hli _ (Quot.mk _ μ)⟩

end Canon.MarkedSurface

end
