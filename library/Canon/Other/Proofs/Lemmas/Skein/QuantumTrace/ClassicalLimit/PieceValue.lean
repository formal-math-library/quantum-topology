import Canon.Other.Proofs.Lemmas.Skein.Stated.EndEdge
import Canon.Other.Proofs.Lemmas.Skein.HeightExchange.EndHeights
import Canon.Other.Proofs.Lemmas.Skein.QuantumTrace.LeadingTerm.TriangleValue
import Canon.Other.Proofs.Lemmas.Skein.QuantumTrace.Uniqueness.TriangleEdges
import Canon.Other.Proofs.Lemmas.Skein.HeightExchange.StackedEndHeights

/-!
# The value of a diagram in an ideal triangle at `ω = 1`

As exchanging the heights of two consecutive ends keeps the class at `ω = 1`, an embedded diagram
of arcs between different sides has there, whatever the heights of its ends, the value of the
stacked one: the product of the corner values of its arcs times the monomial of the sums of its
signs.

## Main results

* `Canon.IdealTriangulation.value_eq_prod_smul_monomial_at_one`
-/

noncomputable section

open Set
open scoped Manifold Matrix

namespace Canon.IdealTriangulation

open Skein BasedQuantumTorus MulOpposite

variable {P : MarkedSurface} {R : Type*} [CommRing R]

/-- At `ω = 1` an algebra map with the values of a triangle sends an embedded diagram of arcs
between different sides to the product of their corner values times the monomial of the sums of
the signs. Of the arc `i` the end `(i, b i)` is on the side after that of the other. -/
theorem value_eq_prod_smul_monomial_at_one (hP : P.IsIdealTriangle) (T : IdealTriangulation P)
    (g : StatedSkeinAlgebra P.puncturedOrientation (1 : Rˣ)⁻¹ →ₐ[R]
      (T.gluing.ChekhovFockAlgebra (1 : Rˣ))ᵐᵒᵖ)
    (hg : T.HasCornerValues 1 fun α =>
      unop (g (StatedSkeinAlgebra.mk P.puncturedOrientation (1 : Rˣ)⁻¹ α)))
    (α : StatedTangle P.punctured) (hα : α.toTangle.IsEmbeddedDiagram) (hloop : α.numLoops = 0)
    (onEdge : α.End → Fin T.numEdges) (hedge : ∀ p, T.EndOnEdge α.toTangle p (onEdge p))
    (b : Fin α.numArcs → Bool)
    (hcorner : ∀ i, ∃ f n, T.side f (n + 1) = onEdge (i, b i) ∧ T.side f n = onEdge (i, !b i)) :
    unop (g (StatedSkeinAlgebra.mk P.puncturedOrientation (1 : Rˣ)⁻¹ α)) =
      (∏ i, if α.state (i, b i) = -1 ∧ α.state (i, !b i) = 1 then (0 : R) else 1) •
        monomial (1 : Rˣ) T.gluing.skewAdjacency (signSum onEdge α.state) := by
  classical
  let mk := StatedSkeinAlgebra.mk (R := R) P.puncturedOrientation (1 : Rˣ)⁻¹
  have hiso : ∀ {a c : StatedTangle P.punctured}, a.IsIsotopic c → mk a = mk c :=
    StatedSkeinAlgebra.mk_congr
  have := P.secondCountableTopology_carrier
  have : LocallyCompactSpace P.punctured := P.punctured.isOpen.locallyCompactSpace
  have hF := (hP.numFaces_eq_one_and_side_injective T).2
  have hne : ∀ i, α.toTangle.endComponent (i, false) ≠ α.toTangle.endComponent (i, true) := by
    intro i he
    obtain ⟨f, n, h1, h2⟩ := hcorner i
    have hside : T.side f (n + 1) ≠ T.side f n := fun h => by simpa using hF f h
    rw [h1, h2] at hside
    have hsame := T.mem_edge_of_sameBoundaryEdge
      ((α.toTangle.sameBoundaryEdge_iff_endComponent_eq _ _).2 he) (hedge (i, false))
    have h3 := T.endOnEdge_unique (hedge (i, true)) hsame
    cases hb : b i <;> rw [hb] at hside
    exacts [hside h3.symm, hside h3]
  obtain ⟨v, hv, hbelow⟩ := hα.exists_stacked_endHeights hne
  have hown := Tangle.injective_endComponent_height (T := α.toTangle)
  have hmk : mk α = mk ⟨hα.withEndHeights v hv, α.state⟩ :=
    (hiso (StatedTangle.isIsotopic_withEndHeights α hα hown fun p q _ => Iff.rfl)).trans
      (StatedTangle.rel_withEndHeights_of_forall_exchange α hα (r := fun a c => mk a = mk c)
        hiso (fun h h' => h.trans h') hown hv
        fun u hu p q h1 h2 h3 _ _ hu' => by
          change StatedSkeinAlgebra.mk _ (1 : Rˣ)⁻¹ _ = StatedSkeinAlgebra.mk _ (1 : Rˣ)⁻¹ _
          rw [inv_one]
          exact α.mk_withEndHeights_swap_of_one hα hu h1 h2 h3 hu')
  obtain ⟨z, hz⟩ := exists_value_eq_zpow_smul_monomial hP T 1 g hg
    ⟨hα.withEndHeights v hv, α.state⟩ hloop
    (fun i s hs t ht e => (hα.2.2.2.2 i i s hs t ht e).2)
    (hα.isEmbeddedDiagram_withEndHeights hv).2.1 onEdge (fun p => hedge p) b hcorner
    (fun i => (i : ℤ)) (fun i j h => Fin.ext (by simpa using h))
    fun i j hij => hbelow i j (Fin.lt_def.2 (by exact_mod_cast hij))
  show unop (g (mk α)) = _
  rw [hmk]
  simpa [mk] using hz

end Canon.IdealTriangulation

end
