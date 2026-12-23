import Canon.Other.Proofs.Lemmas.Skein.Stated.ClassSum
import Canon.Other.Proofs.Lemmas.Skein.Stated.EndEdge
import Canon.Other.Proofs.Lemmas.Skein.HeightExchange.EndReorder
import Canon.Other.Proofs.Lemmas.Skein.HeightExchange.StackedEndHeights
import Canon.Other.Proofs.Lemmas.Skein.QuantumTrace.LeadingTerm.TriangleValue
import Canon.Other.Proofs.Lemmas.Skein.QuantumTrace.Uniqueness.TriangleEdges

/-!
# The value of an embedded diagram with one sign in an ideal triangle

Exchanges of the heights of two ends consecutive on a side change a class by a power of the
parameter when the signs are equal. An embedded diagram of arcs between different sides with
one sign has then, whatever the heights of its ends, a power of the parameter times the monomial
of its sums of signs.

## Main results

* `Canon.IdealTriangulation.exists_value_const_eq_zpow_smul_monomial`
-/

noncomputable section

open Set
open scoped Manifold Matrix

namespace Canon.IdealTriangulation

open Skein BasedQuantumTorus MulOpposite

variable {P : MarkedSurface} {R : Type*} [CommRing R]

/-- An algebra map with the values of a triangle sends an embedded diagram of arcs between
different sides with one sign to a power of the parameter times the monomial of its sums of
signs, provided that exchanging the heights of two consecutive ends changes classes by powers of
the parameter. -/
theorem exists_value_const_eq_zpow_smul_monomial (hP : P.IsIdealTriangle) (T : IdealTriangulation P)
    (ω : Rˣ) (g : StatedSkeinAlgebra P.puncturedOrientation ω⁻¹ →ₐ[R]
      (T.gluing.ChekhovFockAlgebra ω)ᵐᵒᵖ)
    (hg : T.HasCornerValues ω fun α =>
      unop (g (StatedSkeinAlgebra.mk P.puncturedOrientation ω⁻¹ α)))
    (β : Tangle P.punctured) (hβ : β.IsEmbeddedDiagram) (hloop : β.numLoops = 0)
    (hne : ∀ i, T.endEdge β (i, false) ≠ T.endEdge β (i, true)) {ε : ℤˣ}
    (hex : ∀ u hu, ∀ p q, β.endComponent p = β.endComponent q → u p < u q →
      (∀ e, β.endComponent e = β.endComponent p → ¬(u p < u e ∧ u e < u q)) →
      ∀ hu', ∃ z : ℤ,
        StatedSkeinAlgebra.mk P.puncturedOrientation ω⁻¹ ⟨hβ.withEndHeights u hu, fun _ => ε⟩ =
          ((ω ^ z : Rˣ) : R) • StatedSkeinAlgebra.mk P.puncturedOrientation ω⁻¹
            ⟨hβ.withEndHeights (u ∘ Equiv.swap p q) hu', fun _ => ε⟩) :
    ∃ z : ℤ,
      unop (g (StatedSkeinAlgebra.mk P.puncturedOrientation ω⁻¹ ⟨β, fun _ => ε⟩)) =
        ((ω ^ z : Rˣ) : R) •
          monomial ω T.gluing.skewAdjacency (signSum (T.endEdge β) fun _ => ε) := by
  classical
  let mk := StatedSkeinAlgebra.mk (R := R) P.puncturedOrientation ω⁻¹
  have hiso : ∀ {a b : StatedTangle P.punctured}, a.IsIsotopic b → mk a = mk b := fun h =>
    StatedSkeinAlgebra.mk_eq_of_isIsotopic h
  have hcomp : ∀ p q, β.endComponent p = β.endComponent q → T.endEdge β p = T.endEdge β q :=
    fun p q h => ((T.endEdge_eq_iff).2 (T.mem_edge_of_sameBoundaryEdge
      ((β.sameBoundaryEdge_iff_endComponent_eq p q).2 h) (T.endOnEdge_endEdge β p))).symm
  obtain ⟨v, hv, hbelow⟩ := hβ.exists_stacked_endHeights fun i h => hne i (hcomp _ _ h)
  -- the class is a power of the parameter times that of the diagram at these levels
  obtain ⟨z, hmk⟩ : ∃ z : ℤ,
      mk ⟨β, fun _ => ε⟩ = ((ω ^ z : Rˣ) : R) • mk ⟨hβ.withEndHeights v hv, fun _ => ε⟩ := by
    have hown := Tangle.injective_endComponent_height (T := β)
    rw [hiso (StatedTangle.isIsotopic_withEndHeights ⟨β, fun _ => ε⟩ hβ hown
      fun p q _ => Iff.rfl)]
    exact StatedTangle.rel_withEndHeights_of_forall_exchange ⟨β, fun _ => ε⟩ hβ
      (r := fun a b => ∃ z : ℤ, mk a = ((ω ^ z : Rˣ) : R) • mk b)
      (fun h => ⟨0, by rw [zpow_zero, Units.val_one, one_smul, hiso h]⟩)
      (fun ⟨a, h₁⟩ ⟨b, h₂⟩ => ⟨a + b, by rw [h₁, h₂, smul_smul, zpow_add, Units.val_mul]⟩)
      hown hv fun u hu p q h1 h2 h3 _ _ hu' => hex u hu p q h1 h2 h3 hu'
  choose b hb using fun i => exists_side_succ_of_ne hP T (T.endEdge β) (hne i)
  obtain ⟨w, hw⟩ := exists_value_eq_zpow_smul_monomial hP T ω g hg
    ⟨hβ.withEndHeights v hv, fun _ => ε⟩ hloop
    (fun i s hs t ht e => (hβ.2.2.2.2 i i s hs t ht e).2)
    (hβ.isEmbeddedDiagram_withEndHeights hv).2.1 (T.endEdge β) (T.endOnEdge_endEdge β) b hb
    (fun i => (i : ℤ)) (fun i j h => Fin.ext (by simpa using h))
    fun i j hij => hbelow i j (by simpa using hij)
  refine ⟨z + w, ?_⟩
  show unop (g (mk _)) = _
  rw [hmk, map_smul, unop_smul]
  show ((ω ^ z : Rˣ) : R) • unop (g (StatedSkeinAlgebra.mk P.puncturedOrientation ω⁻¹ _)) = _
  rw [hw, smul_smul, zpow_add, Units.val_mul, Finset.prod_eq_one fun i _ =>
    if_neg fun h : ε = -1 ∧ ε = 1 => absurd (h.1.symm.trans h.2) (by decide), mul_one]

end Canon.IdealTriangulation
