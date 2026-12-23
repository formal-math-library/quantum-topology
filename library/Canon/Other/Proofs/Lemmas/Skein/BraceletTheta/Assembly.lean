import Canon.Other.Proofs.Lemmas.Skein.BraceletTheta.BoundaryBangle
import Canon.Other.Proofs.Skein.Marked.LocalizedBracelets

/-!
# From the bracelets of laminations to those of the localised algebra

The exponent of a lamination whose curves have colourings is the sum over its curves of the
integer times the coordinates of the crossing numbers. If the bracelet of every lamination is the
theta function of its exponent and every exponent is a signed sum of exponents of curves, negative
on boundary ones only, then the bracelets of the localised algebra are exactly the theta functions.

## Main results

* `Canon.MarkedSurface.IntegerLamination.colouredExponent`;
* `Canon.MarkedSurface.sum_colourExponent_eq`;
* `Canon.MarkedSurface.image_localizedBracelets_eq_thetaFunctions`.
-/

noncomputable section

open scoped LaurentPolynomial

namespace Canon.MarkedSurface

open IdealTriangulation TriangleGluing

variable {S : MarkedSurface} {T : IdealTriangulation S}

/-- The coordinates of the crossing numbers of a colouring in the shifted edges. -/
def colourExponent (T : IdealTriangulation S) (c : Fin T.numFaces × Fin 3 → ℕ) :
    Fin T.numEdges → ℤ :=
  T.gluing.edgeCoordinate (T.gluing.edgeSum fun a => (c a : ℤ))

/-- The exponent of a lamination from colourings of its curves. -/
def IntegerLamination.colouredExponent (X : IntegerLamination S) (T : IdealTriangulation S)
    (c : Fin X.numCurves → Fin T.numFaces × Fin 3 → ℕ) : Fin T.numEdges → ℤ :=
  ∑ i, (X.weight i : ℤ) • colourExponent T (c i)

/-- The exponent of some curves of a lamination. -/
lemma IntegerLamination.colouredExponent_restrict (X : IntegerLamination S)
    (A : Finset (Fin X.numCurves)) (c : Fin X.numCurves → Fin T.numFaces × Fin 3 → ℕ) :
    (X.restrict A).colouredExponent T (fun i => c (A.orderEmbOfFin rfl i)) =
      ∑ i ∈ A, (X.weight i : ℤ) • colourExponent T (c i) := by
  conv_rhs => rw [← Finset.map_orderEmbOfFin_univ A rfl, Finset.sum_map]
  rfl

/-- A combination of crossing numbers that is one of shifted edges has its coefficients as
exponent. -/
lemma sum_colourExponent_eq (hb : S.BoundaryMarked) {J : Type*} [Fintype J] (a : J → ℤ)
    {c : J → Fin T.numFaces × Fin 3 → ℕ} (hc : ∀ i, T.gluing.IsCornerData fun l => (c i l : ℤ))
    {r : Fin T.numEdges → ℤ}
    (h : ∑ i, a i • T.gluing.edgeSum (fun l => (c i l : ℤ)) =
      ∑ j, r j • T.gluing.edgeVector j) :
    ∑ i, a i • colourExponent T (c i) = r := by
  have hG := T.not_transGen_nextCorner hb
  have hli := Fintype.linearIndependent_iff.1 (T.gluing.edgeVector_linearIndependent hG)
  refine funext fun j => sub_eq_zero.1 (hli (fun j => (∑ i, a i • colourExponent T (c i)) j - r j)
    ?_ j)
  simp only [sub_smul, Finset.sum_sub_distrib, Finset.sum_apply, Pi.smul_apply, Finset.sum_smul]
  rw [Finset.sum_comm, sub_eq_zero, ← h]
  refine Finset.sum_congr rfl fun i _ => ?_
  conv_rhs => rw [← T.gluing.sum_edgeCoordinate_smul_edgeVector hG (isBalanced_edgeSum (hc i))]
  rw [Finset.smul_sum]
  exact Finset.sum_congr rfl fun j _ => mul_smul _ _ _

variable {D : Type} [DivisionRing D] [Algebra ℤ[T;T⁻¹] D]
  {ι : MullerAlgebra S ℤ[T;T⁻¹] halfVariable →ₐ[ℤ[T;T⁻¹]] D}
  {Q : QuantumSeed halfVariable D T.gluing.interiorEdges}

/-- If bracelets of laminations are theta functions at their exponents and every exponent is a
signed sum of exponents of the curves of a lamination, negative on boundary curves only, then
every exponent has a theta function and the theta functions are the images of the bracelets of
the localised algebra. -/
theorem image_localizedBracelets_eq_thetaFunctions (hb : S.BoundaryMarked)
    {hC : ∀ x ∈ S.boundary, ∃ p ∈ S.marked, p ∈ connectedComponentIn S.boundary x} {B : ShiftBoxes S}
    {e : LocalizedSkeinAlgebra S ℤ[T;T⁻¹] halfVariable →ₐ[ℤ[T;T⁻¹]] D}
    (he : Function.Injective e) (hcomp : e.comp (MullerAlgebra.toLocalized _ halfVariable) = ι)
    (hQ : T.IsTriangulationSeed ι Q)
    (hbracelet : ∀ (X : IntegerLamination S) (c : Fin X.numCurves → Fin T.numFaces × Fin 3 → ℕ),
      (∀ i, B.HasNormalColour T (X.single i) (c i)) →
        Q.IsThetaFunction (X.colouredExponent T c) (ι (X.quantumBracelet _ halfVariable)))
    (hsurj : ∀ r : Fin T.numEdges → ℤ, ∃ (X : IntegerLamination S)
      (A : Finset (Fin X.numCurves)) (c : Fin X.numCurves → Fin T.numFaces × Fin 3 → ℕ),
      (∀ i ∈ A, (X.single i).IsBoundaryCurve) ∧
      (∀ i, B.HasNormalColour T (X.single i) (c i)) ∧
      ∑ i, ((if i ∈ A then -1 else 1) * (X.weight i : ℤ)) • colourExponent T (c i) = r) :
    (∀ m, ∃ θ, Q.IsThetaFunction m θ) ∧
      e '' localizedBracelets S hb hC = {θ | ∃ m, Q.IsThetaFunction m θ} := by
  classical
  have htheta : ∀ μ : IntegerLamination S,
      ∃ m, Q.IsThetaFunction m (ι (μ.quantumBracelet _ halfVariable)) := fun μ => by
    have hex : ∀ i, ∃ c, B.HasNormalColour T (μ.single i) c := fun i =>
      ShiftBoxes.exists_hasNormalColour
        ⟨fun a b s hs t ht h => ⟨Subsingleton.elim (α := Fin 1) a b,
          (μ.isIrreducible.1 i i s hs t ht h).2⟩, fun _ => μ.isIrreducible.2 i⟩
    choose c hc using hex
    exact ⟨_, hbracelet μ c hc⟩
  have hhit : ∀ r, ∃ x ∈ localizedBracelets S hb hC, Q.IsThetaFunction r (e x) := fun r => by
    obtain ⟨X, A, c, hA, hc, rfl⟩ := hsurj r
    have hM : ι ((X.restrict A).quantumBangle _ halfVariable) =
        Q.M ((X.restrict A).colouredExponent T fun i => c (A.orderEmbOfFin rfl i)) :=
      hQ.map_quantumBangle_eq_edgeCoordinate halfVariable_zpow_injective (X.restrict A)
        (fun i => hA _ (A.orderEmbOfFin_mem rfl i)) fun i => hc _
    have hm := hbracelet (X.restrict Aᶜ) (fun i => c (Aᶜ.orderEmbOfFin rfl i)) fun i => hc _
    rw [X.colouredExponent_restrict] at hM hm
    obtain ⟨x, hx, hθ⟩ :=
      hQ.exists_mem_localizedBracelets_isThetaFunction (hb := hb) (hC := hC) hcomp he X A hA hM hm
    refine ⟨x, hx, ?_⟩
    convert hθ using 1
    rw [← Finset.sum_add_sum_compl A (fun i => ((if i ∈ A then -1 else 1) * (X.weight i : ℤ)) •
      colourExponent T (c i)), sub_eq_neg_add, ← Finset.sum_neg_distrib]
    congr 1
    · exact Finset.sum_congr rfl fun i hi => by rw [if_pos hi, neg_one_mul, neg_smul]
    · exact Finset.sum_congr rfl fun i hi => by rw [if_neg (Finset.mem_compl.1 hi), one_mul]
  refine ⟨fun m => ?_, Set.Subset.antisymm ?_ ?_⟩
  · obtain ⟨x, -, hx⟩ := hhit m
    exact ⟨_, hx⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact hQ.exists_isThetaFunction_apply hcomp htheta hx
  · rintro θ ⟨m, hθ⟩
    obtain ⟨x, hx, hx'⟩ := hhit m
    exact ⟨x, hx, hx'.unique hθ⟩

end Canon.MarkedSurface

end
