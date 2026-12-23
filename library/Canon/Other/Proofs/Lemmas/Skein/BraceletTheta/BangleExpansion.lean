import Canon.Other.Proofs.Lemmas.QuantumGroup.Theta.FrozenQuotient
import Canon.Other.Proofs.Lemmas.Skein.BraceletTheta.BangleDiagram
import Canon.Other.Proofs.Lemmas.Skein.BraceletTheta.BraceletKeySupport
import Canon.Other.Proofs.Lemmas.Skein.BraceletTheta.NormalColourLead
import Canon.Other.Proofs.Lemmas.Skein.BraceletTheta.StateExponents.Coordinates
import Canon.Other.Proofs.Lemmas.Skein.LocalizedBar

/-!
# The expansion of a bangle in the seed of a triangulation

In the seed of a triangulation the class of a coloured diagram with simultaneous ends is pointed
at the coordinates of its colouring, and its coefficients at signings do not vanish. Its exponents
are those of dominated signings and, if it has no arcs, the opposite of the lead occurs with
coefficient one. The bangle of a lamination is such a class, for the sum of the weighted colourings
of its curves, as both are fixed by the bar involution.

## Main results

* `Canon.MarkedSurface.ShiftBoxes.HasNormalColour.exists_expansion`
* `Canon.MarkedSurface.IntegerLamination.exists_bangleExpansion`
-/

noncomputable section

open Submodule MulOpposite
open scoped LaurentPolynomial

namespace Canon

/-- Evaluation at the variable fixes a Laurent polynomial. -/
lemma eval₂_halfVariable (p : ℤ[T;T⁻¹]) :
    LaurentPolynomial.eval₂ (Int.castRingHom ℤ[T;T⁻¹]) MarkedSurface.halfVariable p = p := by
  induction p using LaurentPolynomial.induction_on' with
  | add p q hp hq => rw [map_add, hp, hq]
  | C_mul_T n a =>
    rw [map_mul, LaurentPolynomial.eval₂_C, LaurentPolynomial.eval₂_T, coe_halfVariable_zpow]
    simp

namespace QuantumSeed

variable {ι : Type*} [DecidableEq ι] [Fintype ι] {ex : Finset ι} {k : Type*} [CommRing k] {v : kˣ}
  {F : Type*} [DivisionRing F] [Algebra k F] {S : QuantumSeed v F ex} {m : ι → ℤ}
  {P : (ex →₀ ℕ) → ℤ[T;T⁻¹]} {f : F}

/-- A pointed expansion less the Weyl ordered monomials of some degrees, where its coefficient
is one, lies in the span of the monomials of its other degrees. -/
lemma IsPointedExpansion.sub_sum_mem_span (h : S.IsPointedExpansion m P f)
    (A : Finset (ex →₀ ℕ)) (hA : ∀ n ∈ A,
      LaurentPolynomial.eval₂ (Int.castRingHom k) v (P n) =
        ((v ^ (-seriesPairing S.B S.Λ n m) : kˣ) : k) ∧ P n ≠ 0)
    {E : Set (ι → ℤ)} (hE : ∀ n, P n ≠ 0 → m + seriesExponent S.B n ∈ E) :
    f - ∑ n ∈ A, S.M (m + seriesExponent S.B n) ∈
      span k (S.M '' (E \ ((fun n => m + seriesExponent S.B n) '' (A : Set (ex →₀ ℕ))))) := by
  classical
  obtain ⟨-, s, hs, rfl⟩ := h
  have hsub : A ⊆ s := fun n hn => by_contra fun hn' => (hA n hn).2 (hs n hn')
  rw [← Finset.sum_sdiff hsub, add_sub_assoc, ← Finset.sum_sub_distrib,
    Finset.sum_eq_zero (s := A) fun n hn => ?_, add_zero]
  · refine Submodule.sum_mem _ fun n hn => ?_
    rcases eq_or_ne (P n) 0 with h0 | h0
    · rw [h0, map_zero, zero_smul]
      exact Submodule.zero_mem _
    rw [S.M_mul_M, smul_smul]
    refine Submodule.smul_mem _ _ (M_mem_span_image ⟨hE n h0, ?_⟩)
    rintro ⟨n', hn', e⟩
    exact (Finset.mem_sdiff.1 hn).2 (S.seriesExponent_injective (add_left_cancel e) ▸ hn')
  · rw [(hA n hn).1, S.M_mul_M, smul_smul, ← Units.val_mul, ← zpow_add, sub_eq_zero]
    simp [pairing, seriesPairing]

end QuantumSeed

namespace MarkedSurface

open TriangleGluing BasedQuantumTorus QuantumSeed

variable {S : MarkedSurface} {B : ShiftBoxes S} {T : IdealTriangulation S} {D : Type}
  [DivisionRing D] [Algebra ℤ[T;T⁻¹] D]
  {ι : MullerAlgebra S ℤ[T;T⁻¹] halfVariable →ₐ[ℤ[T;T⁻¹]] D}
  {Q : QuantumSeed halfVariable D T.gluing.interiorEdges}

open scoped Classical in
/-- **The expansion of a coloured diagram.** Its class with simultaneous ends is pointed at the
coordinates of its colouring, with non-zero coefficients at the degrees of signings, and has its
exponents among those of dominated signings. Without arcs and with a non-zero colouring the
opposite of the lead has coefficient one. -/
theorem ShiftBoxes.HasNormalColour.exists_expansion {G : CurveDiagram S}
    {c : Fin T.numFaces × Fin 3 → ℕ} (hc : B.HasNormalColour T G c) (hG : G.IsCrossingless)
    (hQ : T.IsTriangulationSeed ι Q) :
    let g := T.gluing.edgeCoordinate (T.gluing.edgeSum fun l => (c l : ℤ))
    let X := ι (MullerAlgebra.mk ℤ[T;T⁻¹] halfVariable hG.flatLink)
    (∃ P, Q.IsPointedExpansion g P X ∧ ∀ n ∈ T.gluing.signingDegrees c, P n ≠ 0) ∧
      X ∈ span ℤ[T;T⁻¹] (Q.M '' T.gluing.dominatedExponents c) ∧
      X - Q.M g ∈ span ℤ[T;T⁻¹] (Q.M '' (T.gluing.dominatedExponents c \ {g})) ∧
      ((∀ i, G.isArc i = false) → (∃ l, c l ≠ 0) → X - (Q.M g + Q.M (-g)) ∈
        span ℤ[T;T⁻¹] (Q.M '' (T.gluing.dominatedExponents c \ {g, -g}))) := by
  intro g X
  obtain ⟨μ, hμ, hbal, -, hdom, hpow, hz, hsign⟩ := B.exists_colourTrace T halfVariable
  obtain ⟨β, hβr, hβL⟩ := MullerAlgebra.exists_semilinearBar (S := S)
    (LaurentPolynomial.invert (R := ℤ)).toRingEquiv.toRingHom map_invert_halfVariable
  have hcd := hc.isCornerData
  set x := T.gluing.edgeSum fun l => (c l : ℤ) with hx
  set rep := (basis halfVariable⁻¹ T.gluing.skewAdjacency).repr
    (unop (μ (MullerAlgebra.mk ℤ[T;T⁻¹] halfVariable hG.flatLink))) with hrep
  -- an exponent is that of a dominated signing, without places off the interior edges
  have hsupp : ∀ b, rep b ≠ 0 → ∃ (M M' : Fin T.numFaces × Fin 3 → ℕ → Prop)
      (k : Fin T.numEdges → ℕ), T.gluing.IsDominatedSigning c M M' ∧
      (∀ h, k (T.gluing.side h.1 h.2) = ((Finset.range (sideCount c h)).filter (M h)).card) ∧
      (∀ e ∉ T.gluing.interiorEdges, k e = 0) ∧ b = fun e => x e - 2 * k e := fun b hb => by
    obtain ⟨M, M', k, hM, hk, hb⟩ := hdom G hG c hc b hb
    refine ⟨M, M', k, hM, hk, fun e he => ?_, hb⟩
    obtain ⟨h, rfl⟩ := T.gluing.exists_side_eq e
    refine hM.negative_eq_zero k hk h ((T.gluing.ncard_incidences _).resolve_right fun h2 => he ?_)
    simp only [interiorEdges, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, IsInteriorEdge]
    exact h2
  have hlead : ∃ z : ℤ, rep x = ((halfVariable ^ z : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) := by
    obtain ⟨z, hz⟩ := hpow G hG c hc 1 (.inl rfl)
    exact ⟨z, by simpa using hz⟩
  obtain ⟨P, hP, hPne, hPone⟩ := hQ.exists_isPointedExpansion μ hμ hbal hz (β := β)
    hβr hβL (X := MullerAlgebra.mk ℤ[T;T⁻¹] halfVariable hG.flatLink)
    (by rw [hβL, hG.flatLink_reverse]) (x := x)
    (fun b hb => let ⟨_, _, k, _, _, hk, e⟩ := hsupp b hb; ⟨k, hk, e⟩) hlead
  have hB : Q.B = T.gluing.clusterExchangeMatrix := hQ.2.1
  have hE : ∀ n, P n ≠ 0 → g + seriesExponent Q.B n ∈ T.gluing.dominatedExponents c :=
    fun n hn => by
      obtain ⟨M, M', k, hM, hk, -, e⟩ := hsupp _ ((hPne n).1 hn)
      refine ⟨M, M', k, n, hM, hk, fun j => ?_, by rw [hB]⟩
      have := congrFun e j
      rw [Finsupp.mapDomain_apply Subtype.val_injective] at this
      omega
  have h0 : LaurentPolynomial.eval₂ (Int.castRingHom ℤ[T;T⁻¹]) halfVariable (P 0) =
      ((halfVariable ^ (-seriesPairing Q.B Q.Λ 0 g) : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) ∧ P 0 ≠ 0 :=
    ⟨by simp [hP.1, seriesPairing, seriesExponent_zero], by simp [hP.1]⟩
  -- the coefficient at the exponent of a signing survives at parameter one
  have hPs : ∀ n ∈ T.gluing.signingDegrees c, P n ≠ 0 := fun n ⟨M, k, hM, hk, hj⟩ => by
    have h := hsign ℤ (LaurentPolynomial.eval₂ (RingHom.id ℤ) (1 : ℤˣ))
      (Units.ext <| by
        rw [Units.coe_map, MonoidHom.coe_coe, ← zpow_one halfVariable, coe_halfVariable_zpow,
          LaurentPolynomial.eval₂_T]
        simp)
      G hG c hc M k hM hk
    rw [← hx, ← hrep] at h
    have hb : rep (fun e => x e - 2 * k e) ≠ 0 := fun h' => h (by rw [h', map_zero])
    obtain ⟨-, -, k', -, -, hk', e⟩ := hsupp _ hb
    refine (hPne n).2 ?_
    convert hb using 3
    rename_i i
    congr 3
    by_cases hi : i ∈ T.gluing.interiorEdges
    · rw [show n.mapDomain Subtype.val i = n ⟨i, hi⟩ from
        Finsupp.mapDomain_apply Subtype.val_injective n ⟨i, hi⟩, hj ⟨i, hi⟩]
    · rw [Finsupp.mapDomain_of_notMem_range n i fun ⟨j, hj'⟩ => hi (hj' ▸ j.2)]
      have := congrFun e i
      have := hk' i hi
      omega
  refine ⟨⟨P, hP, hPs⟩, ?_, ?_, fun harc hne => ?_⟩
  · simpa using hP.sub_sum_mem_span ∅ (by simp) hE
  · simpa [seriesExponent_zero] using
      hP.sub_sum_mem_span {0} (fun n hn => by rw [Finset.mem_singleton.1 hn]; exact h0) hE
  -- all curves closed: the opposite of the lead
  obtain ⟨z, hzm⟩ := hpow G hG c hc (-1) (.inr harc)
  have hneg : (fun e => ((-1 : ℤˣ) : ℤ) * x e) = fun e => -x e := by simp
  rw [← hx, ← hrep, hneg] at hzm
  obtain ⟨-, -, k, -, -, hk, e⟩ := hsupp _ (by rw [hzm]; exact Units.ne_zero _)
  let n : T.gluing.interiorEdges →₀ ℕ := Finsupp.equivFunOnFinite.symm fun j => k j
  have hmap : ∀ e, n.mapDomain Subtype.val e = k e := fun e => by
    by_cases he : e ∈ T.gluing.interiorEdges
    · exact (Finsupp.mapDomain_apply Subtype.val_injective n ⟨e, he⟩).trans rfl
    · rw [hk e he, Finsupp.mapDomain_of_notMem_range n e fun ⟨j, hj⟩ => he (hj ▸ j.2)]
  have hn : (fun e => x e - 2 * (n.mapDomain Subtype.val e : ℕ)) = fun e => -x e := by
    simp only [hmap, e]
  have hPn := hPone n z (by rw [hn]; exact hzm)
  have hgn : g + seriesExponent Q.B n = -g := by
    rw [hB, ← T.gluing.edgeCoordinate_sub_two_mul x k hk n fun _ => rfl, ← e]
    funext i
    have hxb : T.gluing.IsBalanced x := isBalanced_edgeSum hcd
    have hxb' : T.gluing.IsBalanced fun e => -x e := fun f => by
      obtain ⟨s, hs⟩ := hxb f
      exact ⟨-s, by linarith⟩
    refine mul_left_cancel₀ (two_ne_zero : (2 : ℤ) ≠ 0) ?_
    rw [Pi.neg_apply, mul_neg, T.gluing.two_mul_edgeCoordinate hxb',
      T.gluing.two_mul_edgeCoordinate hxb, show (fun e => -x e) = -x from rfl, Matrix.mulVec_neg]
    split_ifs <;> simp only [Pi.neg_apply] <;> ring
  have hn0 : n ≠ 0 := fun h => by
    obtain ⟨l, hl⟩ := hne
    refine hl (Int.natCast_eq_zero.1 ?_)
    have hk0 : ∀ e, k e = 0 := fun e => by rw [← hmap, h]; simp
    have hx0 : x = 0 := funext fun i => by
      have := congrFun e i
      simp only [hk0, Nat.cast_zero, mul_zero, sub_zero] at this
      simp only [Pi.zero_apply]
      omega
    rw [← corner_edgeSum hcd l, ← hx, hx0]
    simp [corner]
  have h := hP.sub_sum_mem_span {0, n} (fun n' hn' => by
    rcases Finset.mem_insert.1 hn' with rfl | hn'
    · exact h0
    · rw [Finset.mem_singleton.1 hn']
      refine ⟨by rw [eval₂_halfVariable, hPn], ?_⟩
      rw [hPn]
      exact Units.ne_zero _) hE
  rw [Finset.sum_pair hn0.symm, Finset.coe_pair, Set.image_pair, hgn, seriesExponent_zero,
    add_zero] at h
  exact h

namespace IntegerLamination

/-- A bangle that is a power of `v` times a flat link is that link, where the link does not
vanish: the bar involution fixes both. -/
theorem quantumBangle_eq_mk_of_eq_smul {D : Type*} [DivisionRing D] [Algebra ℤ[T;T⁻¹] D]
    {σ : Type*} [DecidableEq σ] [Fintype σ] {ex : Finset σ} (hS : S.BoundaryMarked)
    (Q : QuantumSeed halfVariable D ex) (f : MullerAlgebra S ℤ[T;T⁻¹] halfVariable →ₐ[ℤ[T;T⁻¹]] D)
    (μ : IntegerLamination S) {G : CurveDiagram S} (hG : G.IsCrossingless) {z : ℤ}
    (e : μ.quantumBangle ℤ[T;T⁻¹] halfVariable =
      ((halfVariable ^ z : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) • MullerAlgebra.mk _ _ hG.flatLink)
    (h0 : f (MullerAlgebra.mk _ _ hG.flatLink) ≠ 0) :
    μ.quantumBangle ℤ[T;T⁻¹] halfVariable = MullerAlgebra.mk _ _ hG.flatLink := by
  obtain ⟨β, hβr, hβL⟩ := MullerAlgebra.exists_semilinearBar (S := S)
    (LaurentPolynomial.invert (R := ℤ)).toRingEquiv.toRingHom map_invert_halfVariable
  have hb : β (μ.quantumBangle ℤ[T;T⁻¹] halfVariable) = op (μ.quantumBangle _ _) :=
    IntegerLamination.bar_quantumProduct _ map_invert_halfVariable hβr hβL hS _ (fun a => by simp) μ
  rw [e, Algebra.smul_def, map_mul, hβr, hβL, hG.flatLink_reverse, ← op_mul,
    ← Algebra.commutes, ← Algebra.smul_def, op_inj] at hb
  change LaurentPolynomial.invert _ • _ = _ at hb
  rw [coe_halfVariable_zpow, LaurentPolynomial.invert_T, ← coe_halfVariable_zpow,
    ← coe_halfVariable_zpow] at hb
  have hw := Q.zpow_smul_cancel halfVariable_zpow_injective h0
    (by simpa only [← Algebra.smul_def, map_smul] using congrArg f hb)
  rw [e, show z = 0 by omega, zpow_zero, Units.val_one, one_smul]

open scoped Classical in
/-- **The expansion of a bangle.** The quantum bangle is pointed at the coordinates of its
colouring, with non-zero coefficients at the degrees of signings, its exponents come from dominated
signings, and without arcs and with a non-zero
colouring the opposite of the lead has coefficient one as well. -/
theorem exists_bangleExpansion (hS : S.BoundaryMarked) (hQ : T.IsTriangulationSeed ι Q)
    (ν : IntegerLamination S) {cs : Fin ν.numCurves → Fin T.numFaces × Fin 3 → ℕ}
    (hcs : ∀ i, B.HasNormalColour T (ν.single i) (cs i)) :
    let c := fun l => ∑ i, ν.weight i * cs i l
    let g := T.gluing.edgeCoordinate (T.gluing.edgeSum fun l => (c l : ℤ))
    let X := ι (ν.quantumBangle ℤ[T;T⁻¹] halfVariable)
    (∃ P, Q.IsPointedExpansion g P X ∧ ∀ n ∈ T.gluing.signingDegrees c, P n ≠ 0) ∧
      X ∈ span ℤ[T;T⁻¹] (Q.M '' T.gluing.dominatedExponents c) ∧
      X - Q.M g ∈ span ℤ[T;T⁻¹] (Q.M '' (T.gluing.dominatedExponents c \ {g})) ∧
      ((∀ i, ν.isArc i = false) → (∃ l, c l ≠ 0) → X - (Q.M g + Q.M (-g)) ∈
        span ℤ[T;T⁻¹] (Q.M '' (T.gluing.dominatedExponents c \ {g, -g}))) := by
  intro c g X
  obtain ⟨G, hG, hd, ⟨ρ, hρ, -⟩, hprod⟩ := ν.exists_hasNormalColour_prod ν.weight hS hcs
  rw [show ∑ i, ν.weight i • cs i = c from funext fun l => by simp [c, Finset.sum_apply]] at hd
  obtain ⟨⟨P, hP, hPs⟩, hrest⟩ := hd.exists_expansion hG.1 hQ
  -- both the bangle and the diagram are fixed by the bar involution
  obtain ⟨z₁, hz₁⟩ := ν.quantumBangle_eq_smul_prod ℤ[T;T⁻¹] halfVariable
  obtain ⟨z₂, hz₂⟩ := hprod ℤ[T;T⁻¹] halfVariable
  have hfix : ν.quantumBangle ℤ[T;T⁻¹] halfVariable =
      MullerAlgebra.mk _ _ hG.1.flatLink :=
    quantumBangle_eq_mk_of_eq_smul hS Q ι ν hG.1 (z := z₁ + z₂)
      (by rw [hz₁, hz₂, smul_smul, ← Units.val_mul, ← zpow_add]) hP.ne_zero
  simp only [X, hfix]
  refine ⟨⟨P, hP, hPs⟩, hrest.1, hrest.2.1, fun harc => hrest.2.2 fun k => ?_⟩
  rw [CurveDiagram.isArc_eq_of_single_isIsotopic (hρ k), harc]

end IntegerLamination

end MarkedSurface

end Canon

end
