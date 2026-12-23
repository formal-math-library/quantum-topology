import Canon.Other.Proofs.Lemmas.QuantumGroup.Theta.FrozenQuotient
import Canon.Other.Proofs.Lemmas.Skein.BraceletTheta.NormalColour
import Canon.Other.Proofs.Lemmas.Skein.MullerTrace.BoundaryCurve
import Canon.Other.Proofs.Lemmas.Skein.MullerTrace.SeedModel
import Canon.Other.Proofs.Skein.Marked.LocalizedBracelets

/-!
# Bangles of boundary curves in the seed of a triangulation

In the seed of a triangulation a boundary curve is the variable of a boundary edge, so a bangle of
boundary curves is a monomial with frozen exponent. A member of the localised bracelets is then
the Weyl shift by such an exponent of the image of a bracelet, and every such shift is a member.

## Main statements

* `Canon.MarkedSurface.IntegerLamination.map_quantumBangle_eq_M`;
* `Canon.MarkedSurface.ShiftBoxes.HasNormalColour.exists_edgeCoordinate_eq_single`;
* `Canon.IdealTriangulation.IsTriangulationSeed.exists_frozen_bangle`;
* `Canon.IdealTriangulation.IsTriangulationSeed.map_quantumBangle_eq_edgeCoordinate`;
* `Canon.IdealTriangulation.IsTriangulationSeed.exists_isThetaFunction_apply`;
* `Canon.IdealTriangulation.IsTriangulationSeed.exists_mem_localizedBracelets_isThetaFunction`.
-/

noncomputable section

open scoped LaurentPolynomial

namespace Canon

namespace MarkedSurface.IntegerLamination

variable {S : MarkedSurface} {k : Type*} [CommRing k] {v : kˣ} {ι : Type*} [DecidableEq ι]
  [Fintype ι] {ex : Finset ι} {F : Type*} [DivisionRing F] [Algebra k F]
  (μ : IntegerLamination S)

/-- If the curves of a lamination go to monomials of a seed, their twists are the pairings of the
exponents and the bangle goes to the monomial of the weighted sum of the exponents. -/
theorem map_quantumBangle_eq_M (hS : S.BoundaryMarked) (Q : QuantumSeed v F ex)
    (hv : Function.Injective fun n : ℤ => v ^ n) (f : MullerAlgebra S k v →ₐ[k] F)
    (α : Fin μ.numCurves → ι → ℤ)
    (hf : ∀ i, f (MullerAlgebra.mk k v (μ.componentLink i)) = Q.M (α i)) :
    f (μ.quantumBangle k v) = Q.M (∑ i, (μ.weight i : ℤ) • α i) := by
  set p : ℕ → Polynomial k := fun a => Polynomial.X ^ a
  set m := fun a b => (μ.weight a * μ.weight b : ℤ) * μ.pairTwist a b
  have htw : ∀ a b, a ≠ b → Q.pairing (α a) (α b) = μ.pairTwist a b := fun a b hab => by
    have h := congrArg f (μ.mk_mul_mk_comm (R := k) (v := v) hS hab)
    rw [map_mul, map_smul, map_mul, hf, hf, Q.M_mul_comm] at h
    have := Q.zpow_smul_cancel hv
      (mul_ne_zero (Q.toricFrame.M_ne_zero _) (Q.toricFrame.M_ne_zero _)) h
    omega
  have hfac : ∀ a, f (μ.factor p a) = Q.M ((μ.weight a : ℤ) • α a) := fun a => by
    rw [Q.M_zsmul, zpow_natCast, factor]
    cases μ.isArc a <;> simp [p, hf]
  have hpair : ∀ a (l : List (Fin μ.numCurves)), a ∉ l →
      Q.pairing ((μ.weight a : ℤ) • α a) (l.map fun b => (μ.weight b : ℤ) • α b).sum =
        (l.map (m a)).sum := fun a l => by
    induction l with
    | nil => simp
    | cons b l ih =>
      intro hl
      obtain ⟨hab, hl⟩ := not_or.1 (List.mem_cons.not.1 hl)
      simp only [List.map_cons, List.sum_cons, Q.pairing_add_right, ih hl, m]
      have hsl : Q.pairing ((μ.weight a : ℤ) • α a) (α b) = μ.weight a * Q.pairing (α a) (α b) :=
        Q.toricFrame.pairing_smul_left _ _ _
      rw [Q.pairing_smul_right, hsl, htw a b hab]
      ring
  have hprod : ∀ l : List (Fin μ.numCurves), l.Nodup → f ((l.map (μ.factor p)).prod) =
      ((v ^ pairSum m l : kˣ) : k) • Q.M (l.map fun b => (μ.weight b : ℤ) • α b).sum := fun l => by
    induction l with
    | nil => simp [pairSum, show Q.M 0 = 1 from Q.toricFrame.M_zero]
    | cons a l ih =>
      intro hl
      obtain ⟨ha, hl⟩ := List.nodup_cons.1 hl
      simp only [List.map_cons, List.prod_cons, List.sum_cons, pairSum, map_mul, ih hl, hfac,
        mul_smul_comm, Q.M_mul_M, hpair a l ha, QuantumSeed.units_zpow_smul_smul]
      rw [add_comm (pairSum m l)]
  rw [quantumBangle, μ.quantumProduct_eq_pairSum, map_smul,
    hprod _ (List.nodup_ofFn.2 Function.injective_id), QuantumSeed.units_zpow_smul_smul,
      neg_add_cancel,
    QuantumSeed.units_zpow_zero_smul, List.map_ofFn, List.sum_ofFn]
  rfl

end MarkedSurface.IntegerLamination

open BasedQuantumTorus MulOpposite in
/-- The colouring of a boundary curve has the coordinates of the boundary edge on which the flat
link of the curve lies. -/
theorem MarkedSurface.ShiftBoxes.HasNormalColour.exists_edgeCoordinate_eq_single
    {S : MarkedSurface} {B : ShiftBoxes S} {T : IdealTriangulation S}
    {C : MarkedSurface.CurveDiagram S} {c : Fin T.numFaces × Fin 3 → ℕ} (hb : S.BoundaryMarked)
    (h : B.HasNormalColour T C c) (hC : C.IsBoundaryCurve) :
    ∃ j, T.gluing.IsBoundaryEdge j ∧ T.IsEdgeLink j h.1.flatLink ∧
      T.gluing.edgeCoordinate (T.gluing.edgeSum fun a => (c a : ℤ)) = Pi.single j 1 := by
  obtain ⟨μ, -, -, hlead, -, -, hedge, -⟩ := ShiftBoxes.exists_colourTrace B T (k := ℤ[T;T⁻¹])
    MarkedSurface.halfVariable
  obtain ⟨j, hj, hall, hH⟩ := T.exists_edge_homotopy_of_isBoundaryCurve hC
  obtain ⟨u, hu⟩ := hedge j
  have hl := hlead C h.1 c h
  have hL : T.IsEdgeLink j h.1.flatLink :=
    ⟨⟨hC.1, hC.2.1, fun l => ⟨hall l, fun _ => rfl⟩⟩, hH⟩
  rw [hu _ hL, unop_op] at hl
  have hm : HasUnitLead (((MarkedSurface.halfVariable ^ u : _ˣ) : ℤ[T;T⁻¹]) •
    monomial MarkedSurface.halfVariable⁻¹
      T.gluing.skewAdjacency (T.gluing.edgeVector j)) (T.gluing.edgeVector j) := by
    refine HasUnitLead.smul ⟨?_, fun a ha => le_of_eq ?_⟩ (Units.isUnit _)
    · rw [← basis_apply, Module.Basis.repr_self, Finsupp.single_eq_same]
      exact isUnit_one
    · rw [← basis_apply, Module.Basis.repr_self] at ha
      exact (Finsupp.single_apply_ne_zero.1 ha).1
  refine ⟨j, hj, hL, funext fun e => ?_⟩
  rw [hl.eq hm, T.gluing.edgeCoordinate_edgeVector (T.not_transGen_nextCorner hb)]
  simp [Pi.single_apply, eq_comm]

namespace IdealTriangulation.IsTriangulationSeed

open MarkedSurface

section

variable {S : MarkedSurface} {T : IdealTriangulation S} {k : Type*} [CommRing k] {v : kˣ}
  {D : Type*} [DivisionRing D] [Algebra k D] {ι : MullerAlgebra S k v →ₐ[k] D}
  {Q : QuantumSeed v D T.gluing.interiorEdges}

/-- A bangle of boundary curves is a monomial of the seed with frozen exponent. -/
theorem exists_frozen_bangle (hQ : T.IsTriangulationSeed ι Q)
    (hv : Function.Injective fun n : ℤ => v ^ n) (ν : IntegerLamination S)
    (hν : ∀ i, (ν.single i).IsBoundaryCurve) :
    ∃ f₀ : Fin T.numEdges → ℤ, (∀ j ∈ T.gluing.interiorEdges, f₀ j = 0) ∧
      ι (ν.quantumBangle k v) = Q.M f₀ := by
  have hedge : ∀ i, ∃ j, T.gluing.IsBoundaryEdge j ∧ T.IsEdgeLink j (ν.componentLink i) :=
    fun i => by
    obtain ⟨j, hj, hall, hH⟩ := T.exists_edge_homotopy_of_isBoundaryCurve (hν i)
    exact ⟨j, hj, ⟨rfl, (hν i).2.1, fun l => ⟨hall l, fun _ => rfl⟩⟩, hH⟩
  choose j hj hL using hedge
  refine ⟨∑ i, (ν.weight i : ℤ) • Pi.single (j i) 1, fun l hl => ?_,
    ν.map_quantumBangle_eq_M hQ.1 Q hv ι _ fun i => ((hQ.2.2.2 _).2 _ (hL i)).symm⟩
  rw [Finset.sum_apply]
  refine Finset.sum_eq_zero fun i _ => ?_
  have hne : l ≠ j i := fun e => by
    have h₂ : (T.gluing.incidences l).ncard = 2 := by
      simpa [TriangleGluing.interiorEdges, TriangleGluing.IsInteriorEdge] using hl
    have h₁ : (T.gluing.incidences (j i)).ncard = 1 := hj i
    rw [e, h₁] at h₂
    omega
  simp [hne]

/-- The exponent of a bangle of boundary curves is the weighted sum of the coordinates of their
colourings. -/
theorem map_quantumBangle_eq_edgeCoordinate (hQ : T.IsTriangulationSeed ι Q)
    (hv : Function.Injective fun n : ℤ => v ^ n) {B : ShiftBoxes S} (ν : IntegerLamination S)
    (hν : ∀ i, (ν.single i).IsBoundaryCurve) {c : Fin ν.numCurves → Fin T.numFaces × Fin 3 → ℕ}
    (hc : ∀ i, B.HasNormalColour T (ν.single i) (c i)) :
    ι (ν.quantumBangle k v) = Q.M (∑ i, (ν.weight i : ℤ) •
      T.gluing.edgeCoordinate (T.gluing.edgeSum fun a => (c i a : ℤ))) :=
  ν.map_quantumBangle_eq_M hQ.1 Q hv ι _ fun i => by
    obtain ⟨j, -, hL, hco⟩ := (hc i).exists_edgeCoordinate_eq_single hQ.1 (hν i)
    rw [hco]
    exact ((hQ.2.2.2 j).2 _ hL).symm

end

variable {S : MarkedSurface} {hb : S.BoundaryMarked}
  {hC : ∀ x ∈ S.boundary, ∃ p ∈ S.marked, p ∈ connectedComponentIn S.boundary x} {T : IdealTriangulation S} {D : Type}
  [DivisionRing D] [Algebra ℤ[T;T⁻¹] D]
  {ι : MullerAlgebra S ℤ[T;T⁻¹] halfVariable →ₐ[ℤ[T;T⁻¹]] D}
  {Q : QuantumSeed halfVariable D T.gluing.interiorEdges}
  {e : LocalizedSkeinAlgebra S ℤ[T;T⁻¹] halfVariable →ₐ[ℤ[T;T⁻¹]] D}

/-- If all quantum bracelets of the Muller algebra are theta functions, so is the image of every
member of the localised bracelets. -/
theorem exists_isThetaFunction_apply (hQ : T.IsTriangulationSeed ι Q)
    (hcomp : e.comp (MullerAlgebra.toLocalized ℤ[T;T⁻¹] halfVariable) = ι)
    (hθ : ∀ μ : IntegerLamination S, ∃ m, Q.IsThetaFunction m (ι (μ.quantumBracelet _ _)))
    {x : LocalizedSkeinAlgebra S ℤ[T;T⁻¹] halfVariable} (hx : x ∈ localizedBracelets S hb hC) :
    ∃ m, Q.IsThetaFunction m (e x) := by
  obtain ⟨X, A, s, hA, h₁, h₂⟩ := hx
  obtain ⟨f₀, hf, hy⟩ := hQ.exists_frozen_bangle halfVariable_zpow_injective (X.restrict A)
    fun i => hA _ (Finset.orderEmbOfFin_mem A rfl i)
  obtain ⟨m, hm⟩ := hθ (X.restrict Aᶜ)
  obtain ⟨P, hP, -⟩ := hm.isPointedExpansion
  have hc : ∀ a, e (MullerAlgebra.toLocalized _ _ a) = ι a := DFunLike.congr_fun hcomp
  refine ⟨m + -f₀, ?_⟩
  rw [hP.eq_weylShift_of_mul_M halfVariable_zpow_injective hf (x := e x) (s := s)
    (by rw [← hy, ← hc, ← hc, ← map_mul, ← map_smul, h₁])
    (by rw [← hy, ← hc, ← hc, ← map_mul, ← map_smul, h₂])]
  exact hm.frozenShift fun l hl => by simp [hf l hl]

/-- If the bangle of some boundary curves of a lamination has exponent `f₀` and the bracelet of
its other curves is the theta function of `m`, a member goes to the theta function of `m - f₀`. -/
theorem exists_mem_localizedBracelets_isThetaFunction (hQ : T.IsTriangulationSeed ι Q)
    (hcomp : e.comp (MullerAlgebra.toLocalized ℤ[T;T⁻¹] halfVariable) = ι)
    (he : Function.Injective e) (X : IntegerLamination S) (A : Finset (Fin X.numCurves))
    (hA : ∀ i ∈ A, (X.single i).IsBoundaryCurve) {m f₀ : Fin T.numEdges → ℤ}
    (hy : ι ((X.restrict A).quantumBangle _ _) = Q.M f₀)
    (hθ : Q.IsThetaFunction m (ι ((X.restrict Aᶜ).quantumBracelet _ _))) :
    ∃ x ∈ localizedBracelets S hb hC, Q.IsThetaFunction (m - f₀) (e x) := by
  obtain ⟨g₀, hf, hg⟩ := hQ.exists_frozen_bangle halfVariable_zpow_injective (X.restrict A)
    fun i => hA _ (Finset.orderEmbOfFin_mem A rfl i)
  obtain rfl : g₀ = f₀ := Q.linearIndependent_M.injective (hg.symm.trans hy)
  obtain ⟨P, hP, -⟩ := hθ.isPointedExpansion
  have hc : ∀ a, e (MullerAlgebra.toLocalized _ _ a) = ι a := DFunLike.congr_fun hcomp
  obtain ⟨u, hu⟩ := isUnit_map_boundaryBangle (MullerAlgebra.toLocalized ℤ[T;T⁻¹] halfVariable)
    isUnit_toLocalized_boundaryCurve (X.restrict A)
    fun i => hA _ (Finset.orderEmbOfFin_mem A rfl i)
  set b := MullerAlgebra.toLocalized ℤ[T;T⁻¹] halfVariable ((X.restrict Aᶜ).quantumBracelet _ _)
  set s := Q.pairing m g₀ with hs
  have hcomm : b * ↑u = ((halfVariable ^ (2 * s) : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) • (↑u * b) := he <| by
    rw [map_mul, map_smul, map_mul, hu, hc, hc, hy]
    exact hP.mul_M_frozen hf
  set x := ((halfVariable ^ s : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) • (b * ↑u⁻¹) with hx
  have h₁ : x * ↑u = ((halfVariable ^ s : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) • b := by
    rw [hx, smul_mul_assoc, Units.inv_mul_cancel_right]
  have h₂ : ↑u * x = ((halfVariable ^ (-s) : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) • b := by
    refine (Units.mul_left_inj u).1 ?_
    show ↑u * x * ↑u = _ • b * ↑u
    rw [mul_assoc, h₁, mul_smul_comm, smul_mul_assoc, hcomm, smul_smul, ← Units.val_mul,
      ← zpow_add, show -s + 2 * s = s by ring]
  refine ⟨x, ⟨X, A, s, hA, by rw [← hu]; exact h₁, by rw [← hu]; exact h₂⟩, ?_⟩
  rw [sub_eq_add_neg, hP.eq_weylShift_of_mul_M halfVariable_zpow_injective hf
    (x := e x) (s := s) (by rw [← hy, ← hc, ← hc, ← map_mul, ← map_smul, ← hu, h₁])
    (by rw [← hy, ← hc, ← hc, ← map_mul, ← map_smul, ← hu, h₂])]
  exact hθ.frozenShift fun l hl => by simp [hf l hl]

end IdealTriangulation.IsTriangulationSeed

end Canon
