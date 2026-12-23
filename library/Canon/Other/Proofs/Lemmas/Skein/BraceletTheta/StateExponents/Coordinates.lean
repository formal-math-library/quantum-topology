import Canon.Other.Proofs.Lemmas.QuantumGroup.Scattering.Series
import Canon.Other.Proofs.Lemmas.QuantumGroup.Theta.Expansion
import Canon.Other.Proofs.Lemmas.Skein.BasedQuantumTorus.Bar
import Canon.Other.Proofs.Lemmas.Skein.LocalizedBar
import Canon.Other.Proofs.Lemmas.Skein.MullerTrace.EdgeLinkValue.Value
import Canon.Other.Proofs.Lemmas.Skein.MullerTrace.FlipRelation
import Canon.Other.Proofs.Lemmas.Skein.MullerTrace.SeedModel
import Canon.Other.Proofs.Lemmas.Skein.MullerTrace.Transport
import Canon.Other.Proofs.Lemmas.Skein.QuantumTrace.Specialisation

/-!
# From exponents of a trace to an expansion in the seed

The shifted edges give balanced exponents coordinates. Lowering a balanced exponent by twice a
degree `n` of the seed adds `B n` to its coordinates. So an element whose trace has all exponents
of the form `x - 2 n`, and a power of `v` at `x`, is pointed at the coordinates `m` of `x` in the
seed of the triangulation: the bar involution fixes the monomials of the seed, and an element it
fixes has the coefficient one at `m`.

## Main results

* `Canon.TriangleGluing.edgeCoordinate_sub_two_mul`
* `Canon.IdealTriangulation.exists_torusCoordinates`
* `Canon.IdealTriangulation.IsTriangulationSeed.exists_isPointedExpansion`
-/

noncomputable section

open scoped LaurentPolynomial
open Matrix MulOpposite

namespace Canon

namespace TriangleGluing

variable {E F : Type*} [Fintype E] (G : TriangleGluing E F)

/-- Lowering an exponent by twice a degree of the seed adds the exchange matrix at the degree to
the coordinates. -/
theorem edgeCoordinate_sub_two_mul (x : E → ℤ) (k : E → ℕ)
    (hk : ∀ e ∉ G.interiorEdges, k e = 0) (n : G.interiorEdges →₀ ℕ)
    (hn : ∀ j : G.interiorEdges, n j = k j) :
    G.edgeCoordinate (fun e => x e - 2 * k e) =
      G.edgeCoordinate x + QuantumSeed.seriesExponent G.clusterExchangeMatrix n := by
  classical
  have hbd : ∀ e, G.IsBoundaryEdge e → k e = 0 := fun e he => hk e fun hmem => by
    simp only [interiorEdges, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, IsInteriorEdge] at hmem
    rw [IsBoundaryEdge] at he
    omega
  funext e
  have hB : QuantumSeed.seriesExponent G.clusterExchangeMatrix n e =
      -∑ i, G.skewAdjacency e i * k i := by
    simp only [QuantumSeed.seriesExponent, mulVec, dotProduct, clusterExchangeMatrix, hn, neg_mul,
      Finset.sum_neg_distrib]
    rw [Finset.sum_coe_sort G.interiorEdges fun i => G.skewAdjacency e i * (k i : ℤ)]
    exact congrArg Neg.neg
      (Finset.sum_subset (Finset.subset_univ _) fun i _ hi => by simp [hk i hi])
  have hσ : (G.skewAdjacency *ᵥ fun i => x i - 2 * (k i : ℤ)) e =
      (G.skewAdjacency *ᵥ x) e - 2 * ∑ i, G.skewAdjacency e i * k i := by
    simp only [mulVec, dotProduct, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
    exact congrArg _ (Finset.sum_congr rfl fun i _ => by ring)
  rw [Pi.add_apply, edgeCoordinate, edgeCoordinate, hB, hσ]
  split_ifs with he
  · rw [hbd e he]
    omega
  · omega

end TriangleGluing

namespace IdealTriangulation

open MarkedSurface BasedQuantumTorus

variable {S : MarkedSurface}

/-- The class of a link of an edge is fixed by the bar involution. -/
lemma IsEdgeLink.bar_eq {T : IdealTriangulation S} {i : Fin T.numEdges} {L : Link S}
    (hL : T.IsEdgeLink i L) {k : Type*} [CommRing k] {v : kˣ}
    {β : MullerAlgebra S k v →+* (MullerAlgebra S k v)ᵐᵒᵖ}
    (hβ : ∀ L, β (MullerAlgebra.mk k v L) = op (MullerAlgebra.mk k v L.reverse)) :
    β (MullerAlgebra.mk k v L) = op (MullerAlgebra.mk k v L) := by
  obtain ⟨⟨hone, hirr, hends⟩, -⟩ := hL
  rw [Link.mk_eq_mk_flatLink hone hirr.1 hends, hβ, hirr.1.flatLink_reverse]

variable (T : IdealTriangulation S) {k : Type*} [CommRing k] {v : kˣ}

/-- A trace with a power of `v` on each edge factors through the torus of the orientation matrix:
its coefficient at the combination `a` of shifted edges is the coefficient at `a` times a power of
`v` linear in `a`. -/
theorem exists_torusCoordinates (hb : S.BoundaryMarked)
    (μ : MullerAlgebra S k v →ₐ[k] (T.gluing.ChekhovFockAlgebra v⁻¹)ᵐᵒᵖ)
    (hμ : Function.Injective μ) (hbal : ∀ y, unop (μ y) ∈ T.gluing.balancedAlgebra v⁻¹)
    (hlink : ∀ i, ∃ L, T.IsEdgeLink i L) (z : Fin T.numEdges → ℤ)
    (hz : ∀ i L, T.IsEdgeLink i L → μ (MullerAlgebra.mk k v L) =
      op (((v ^ z i : kˣ) : k) • monomial v⁻¹ T.gluing.skewAdjacency (T.gluing.edgeVector i))) :
    ∃ φ : MullerAlgebra S k v →ₐ[k] BasedQuantumTorus v T.gluing.orientationMatrix,
      Function.Injective φ ∧
      (∀ i L, T.IsEdgeLink i L →
        φ (MullerAlgebra.mk k v L) = gen v T.gluing.orientationMatrix i) ∧
      ∀ X a, (basis v⁻¹ T.gluing.skewAdjacency).repr (unop (μ X))
          (∑ i, a i • T.gluing.edgeVector i) =
        ((v ^ (z ⬝ᵥ a) : kˣ) : k) * (basis v T.gluing.orientationMatrix).repr (φ X) a := by
  classical
  have hc := T.not_transGen_nextCorner hb
  obtain ⟨φ, hφ, hgen, -⟩ :=
    T.exists_torusEmbedding hb μ hμ hbal fun i => ⟨v ^ z i, hz i⟩
  obtain ⟨ψ, -, hψ, -⟩ := T.gluing.exists_edgeTorusHom hc v
  obtain ⟨σ, -, hσ⟩ :=
    exists_algEquiv_smul_gen v T.gluing.orientationMatrix fun i => v ^ z i
  have hsum : ∀ a : Fin T.numEdges → ℤ, (∏ i, (v ^ z i) ^ a i : kˣ) = v ^ (z ⬝ᵥ a) := fun a => by
    simp only [← zpow_mul, dotProduct]
    induction (Finset.univ : Finset (Fin T.numEdges)) using Finset.induction_on with
    | empty => simp
    | insert i s hi ih => rw [Finset.prod_insert hi, Finset.sum_insert hi, ih, _root_.zpow_add]
  have hG : ∀ a, ψ (σ (monomial v _ a)) = op (((v ^ (z ⬝ᵥ a) : kˣ) : k) •
      monomial v⁻¹ _ (∑ i, a i • T.gluing.edgeVector i)) := fun a => by
    rw [hσ, hsum, map_smul, hψ, op_smul]
  choose L hL using fun i => hlink i
  have hμφ : μ = (ψ.comp σ.toAlgHom).comp φ :=
    eq_comp_of_apply_gen (x := fun i => MullerAlgebra.mk k v (L i)) hφ
      (fun i => hgen i _ (hL i)) μ _ fun i => by
        rw [hz i _ (hL i)]
        change _ = ψ (σ _)
        rw [gen, hG]
        simp [Pi.single_apply, ite_smul, dotProduct_single]
  have hinj : Function.Injective fun a : Fin T.numEdges → ℤ =>
      ∑ i, a i • T.gluing.edgeVector i := fun a b e =>
    funext (Fintype.linearIndependent_iffₛ.1 (T.gluing.edgeVector_linearIndependent hc) a b e)
  refine ⟨φ, hφ, hgen, fun X a => ?_⟩
  rw [hμφ]
  change (basis v⁻¹ T.gluing.skewAdjacency).repr (unop (ψ (σ (φ X)))) _ = _
  generalize φ X = y
  induction mem_span_monomial v _ y using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨a', rfl⟩ := h
    rw [hG, unop_op, map_smul, Finsupp.smul_apply, basis_repr_monomial, basis_repr_monomial,
      smul_eq_mul, Finsupp.single_apply, Finsupp.single_apply]
    rcases eq_or_ne a' a with rfl | hne
    · rw [if_pos rfl, if_pos rfl]
    · rw [if_neg fun e => hne (hinj e), if_neg hne, mul_zero, mul_zero]
  | zero => simp
  | add y y' _ _ hy hy' => simp only [map_add, unop_add, Finsupp.add_apply, hy, hy', mul_add]
  | smul r y _ hy =>
    simp only [map_smul, unop_smul, Finsupp.smul_apply, smul_eq_mul, hy, mul_left_comm]

open QuantumSeed in
/-- **An expansion from the exponents of a trace.** An element fixed by the bar involution whose
trace has all exponents of the form `x - 2 n`, with a power of `v` at `x`, has a pointed expansion
at the coordinates of `x` in the seed, and its degrees are the `n` at which the trace has a
non-zero coefficient; at a coefficient which is a power of `v` it is that of the Weyl ordered
monomial. -/
theorem IsTriangulationSeed.exists_isPointedExpansion {T : IdealTriangulation S} {D : Type*}
    [DivisionRing D] [Algebra ℤ[T;T⁻¹] D]
    {ι : MullerAlgebra S ℤ[T;T⁻¹] halfVariable →ₐ[ℤ[T;T⁻¹]] D}
    {Q : QuantumSeed halfVariable D T.gluing.interiorEdges} (hQ : T.IsTriangulationSeed ι Q)
    (μ : MullerAlgebra S ℤ[T;T⁻¹] halfVariable →ₐ[ℤ[T;T⁻¹]]
      (T.gluing.ChekhovFockAlgebra (halfVariable : ℤ[T;T⁻¹]ˣ)⁻¹)ᵐᵒᵖ)
    (hμ : Function.Injective μ)
    (hbal : ∀ y, unop (μ y) ∈ T.gluing.balancedAlgebra (halfVariable : ℤ[T;T⁻¹]ˣ)⁻¹)
    (hz : ∀ i, ∃ z : ℤ, ∀ L, T.IsEdgeLink i L →
      μ (MullerAlgebra.mk ℤ[T;T⁻¹] halfVariable L) =
        op (((halfVariable ^ z : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) •
          monomial halfVariable⁻¹ T.gluing.skewAdjacency (T.gluing.edgeVector i)))
    {β : MullerAlgebra S ℤ[T;T⁻¹] halfVariable →+*
      (MullerAlgebra S ℤ[T;T⁻¹] halfVariable)ᵐᵒᵖ}
    (hβr : ∀ r, β (algebraMap ℤ[T;T⁻¹] _ r) =
      op (algebraMap ℤ[T;T⁻¹] _ (LaurentPolynomial.invert r)))
    (hβL : ∀ L, β (MullerAlgebra.mk _ _ L) = op (MullerAlgebra.mk _ _ L.reverse))
    {X : MullerAlgebra S ℤ[T;T⁻¹] halfVariable} (hX : β X = op X) {x : Fin T.numEdges → ℤ}
    (hsupp : ∀ b, (basis halfVariable⁻¹ T.gluing.skewAdjacency).repr (unop (μ X)) b ≠ 0 →
      ∃ k : Fin T.numEdges → ℕ, (∀ e ∉ T.gluing.interiorEdges, k e = 0) ∧
        b = fun e => x e - 2 * k e)
    (hlead : ∃ z : ℤ, (basis halfVariable⁻¹ T.gluing.skewAdjacency).repr (unop (μ X)) x =
      ((halfVariable ^ z : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹])) :
    ∃ P, Q.IsPointedExpansion (T.gluing.edgeCoordinate x) P (ι X) ∧
      (∀ n, P n ≠ 0 ↔ (basis halfVariable⁻¹ T.gluing.skewAdjacency).repr (unop (μ X))
        (fun e => x e - 2 * (n.mapDomain Subtype.val e : ℕ)) ≠ 0) ∧
      ∀ n (l : ℤ), (basis halfVariable⁻¹ T.gluing.skewAdjacency).repr (unop (μ X))
          (fun e => x e - 2 * (n.mapDomain Subtype.val e : ℕ)) =
            ((halfVariable ^ l : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) →
        P n = ((halfVariable ^ (-seriesPairing Q.B Q.Λ n (T.gluing.edgeCoordinate x)) :
          ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) := by
  classical
  choose z hz using hz
  have hb : S.BoundaryMarked := hQ.1
  have hc := T.not_transGen_nextCorner hb
  obtain ⟨φ, hφ, hgen, hcoef⟩ :=
    T.exists_torusCoordinates hb μ hμ hbal (fun i => (hQ.2.2.2 i).1) z hz
  obtain ⟨g, -, hg, hι⟩ := hQ.exists_comp_eq hφ hgen
  set c := (basis halfVariable⁻¹ T.gluing.skewAdjacency).repr (unop (μ X))
  set r := (basis halfVariable T.gluing.orientationMatrix).repr (φ X)
  set m := T.gluing.edgeCoordinate x
  obtain ⟨z₀, hlead⟩ := hlead
  -- the bar involution of the torus fixes the coefficients
  have hinvert : ∀ a, LaurentPolynomial.invert (r a) = r a := fun a => by
    set τ : ℤ[T;T⁻¹] →+* ℤ[T;T⁻¹] :=
      (LaurentPolynomial.invert (R := ℤ)).toRingEquiv.toRingHom
    have hτ : Units.map (τ : ℤ[T;T⁻¹] →* ℤ[T;T⁻¹]) halfVariable = halfVariable⁻¹ := by
      rw [← inv_inv (Units.map _ _), ← map_inv, map_invert_halfVariable]
    obtain ⟨Θ, hΘr, hΘm, hΘ⟩ :=
      exists_barHom (u := (halfVariable : ℤ[T;T⁻¹]ˣ)) T.gluing.orientationMatrix_skew τ hτ
    choose L hL using fun i => (hQ.2.2.2 i).1
    have h : (RingHom.op φ.toRingHom).comp β = Θ.comp φ.toRingHom :=
      ringHom_eq_comp_of_apply_gen (x := fun i => MullerAlgebra.mk _ _ (L i)) hφ
        (fun i => hgen i _ (hL i)) _ Θ
        (fun s => by
          rw [hΘr]
          show op (φ (unop (β _))) = _
          rw [hβr, unop_op, AlgHom.commutes]
          rfl)
        fun i => by
          show op (φ (unop (β _))) = _
          rw [(hL i).bar_eq hβL, unop_op, hgen i _ (hL i), gen, hΘm]
    have := congrArg (fun F => unop (F X)) h
    simp only [RingHom.comp_apply, RingHom.op, Equiv.coe_fn_mk] at this
    change φ (unop (β X)) = unop (Θ (φ X)) at this
    rw [hX, unop_op] at this
    conv_rhs => rw [show r = (basis halfVariable T.gluing.orientationMatrix).repr (φ X) from rfl,
      this, hΘ]
    rfl
  have hbalance : ∀ b, c b ≠ 0 → T.gluing.IsBalanced b := fun b hb' =>
    QuantumTrace.isBalanced_of_mem_support (hbal X) (Finsupp.mem_support_iff.2 hb')
  have hx : T.gluing.IsBalanced x := hbalance x (by rw [hlead]; exact Units.ne_zero _)
  -- exponent `x - 2 n` has the coordinates `m + B n`
  have hcn : ∀ n : T.gluing.interiorEdges →₀ ℕ,
      c (fun e => x e - 2 * (n.mapDomain Subtype.val e : ℕ)) =
      ((halfVariable ^ (z ⬝ᵥ (m + seriesExponent T.gluing.clusterExchangeMatrix n)) : ℤ[T;T⁻¹]ˣ) :
        ℤ[T;T⁻¹]) * r (m + seriesExponent T.gluing.clusterExchangeMatrix n) := fun n => by
    rw [← T.gluing.edgeCoordinate_sub_two_mul x (fun e => n.mapDomain Subtype.val e)
      (fun e he => Finsupp.mapDomain_of_notMem_range n e fun ⟨j, hj⟩ => he (hj ▸ j.2)) n
      fun j => (Finsupp.mapDomain_apply Subtype.val_injective n j).symm,
      ← hcoef, T.gluing.sum_edgeCoordinate_smul_edgeVector hc]
    intro f
    obtain ⟨s, hs⟩ := hx f
    refine ⟨s - (n.mapDomain Subtype.val (T.gluing.side f 0) : ℕ) -
      (n.mapDomain Subtype.val (T.gluing.side f 1) : ℕ) -
      (n.mapDomain Subtype.val (T.gluing.side f 2) : ℕ), ?_⟩
    linarith
  -- a coefficient that is a power of `v` is one, the bar involution fixing it
  have hone : ∀ (n : T.gluing.interiorEdges →₀ ℕ) (l : ℤ),
      c (fun e => x e - 2 * (n.mapDomain Subtype.val e : ℕ)) =
        ((halfVariable ^ l : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) →
      r (m + seriesExponent T.gluing.clusterExchangeMatrix n) = 1 := fun n l hl => by
    rw [hcn] at hl
    set a := m + seriesExponent T.gluing.clusterExchangeMatrix n
    have hr : r a = ((halfVariable ^ (l - z ⬝ᵥ a) : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) := by
      rw [zpow_sub, Units.val_mul, ← hl, mul_comm, ← mul_assoc, ← Units.val_mul, inv_mul_cancel,
        Units.val_one, one_mul]
    have hfix := hinvert a
    rw [hr, coe_halfVariable_zpow, LaurentPolynomial.invert_T, ← coe_halfVariable_zpow,
      ← coe_halfVariable_zpow] at hfix
    have := halfVariable_zpow_injective (Units.ext hfix)
    rw [hr, show l - z ⬝ᵥ a = 0 by omega, zpow_zero, Units.val_one]
  have hm : r m = 1 := by
    simpa using hone 0 z₀ (by simpa using hlead)
  let P : (T.gluing.interiorEdges →₀ ℕ) → ℤ[T;T⁻¹] := fun n =>
    ((halfVariable ^
        (-(m ⬝ᵥ T.gluing.orientationMatrix *ᵥ seriesExponent T.gluing.clusterExchangeMatrix n)) :
      ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) * r (m + seriesExponent T.gluing.clusterExchangeMatrix n)
  have hBQ : Q.B = T.gluing.clusterExchangeMatrix := hQ.2.1
  have hΛQ : Q.Λ = T.gluing.orientationMatrix := hQ.2.2.1
  have hinjn : Function.Injective fun n : T.gluing.interiorEdges →₀ ℕ =>
      m + seriesExponent T.gluing.clusterExchangeMatrix n := fun a b e =>
    Q.seriesExponent_injective (by rw [hBQ]; exact add_left_cancel e)
  refine ⟨P, ⟨?_, r.support.preimage _ hinjn.injOn, fun n hn => ?_, ?_⟩, fun n => ?_,
    fun n l hl => ?_⟩
  · simp [P, hm]
  · simp only [Finset.mem_preimage, Finsupp.mem_support_iff, not_not] at hn
    simp [P, hn]
  · rw [hι, AlgHom.comp_apply, ← sum_repr_smul_monomial _ _ (φ X), map_sum, hBQ]
    refine Eq.trans ?_
      (Finset.sum_preimage (fun n => m + seriesExponent T.gluing.clusterExchangeMatrix n)
      r.support hinjn.injOn (fun a => r a • Q.M a) fun a ha hout => ?_).symm |>.trans
        (Finset.sum_congr rfl fun n _ => ?_)
    · exact Finset.sum_congr rfl fun a _ => by rw [map_smul, hg]
    · -- every exponent of the support is of that form
      exfalso
      have hne : c (∑ i, a i • T.gluing.edgeVector i) ≠ 0 := by
        rw [hcoef]
        exact mul_ne_zero (Units.ne_zero _) (Finsupp.mem_support_iff.1 ha)
      obtain ⟨k, hk, hab⟩ := hsupp _ hne
      refine hout ⟨Finsupp.equivFunOnFinite.symm fun j => k j, ?_⟩
      show m + _ = a
      rw [← T.gluing.edgeCoordinate_sub_two_mul x k hk _ fun j => rfl, ← hab]
      exact funext (Fintype.linearIndependent_iffₛ.1 (T.gluing.edgeVector_linearIndependent hc) _ a
        (T.gluing.sum_edgeCoordinate_smul_edgeVector hc (hbalance _ hne)))
    · have hev : ∀ p : ℤ[T;T⁻¹],
          LaurentPolynomial.eval₂ (Int.castRingHom ℤ[T;T⁻¹]) halfVariable p = p := fun p => by
        induction p using LaurentPolynomial.induction_on' with
        | add p q hp hq => rw [map_add, hp, hq]
        | C_mul_T n a =>
          rw [map_mul, LaurentPolynomial.eval₂_C, LaurentPolynomial.eval₂_T, coe_halfVariable_zpow]
          simp
      rw [hev, Q.M_mul, hΛQ, smul_smul, mul_comm (P n), ← mul_assoc, ← Units.val_mul, ← zpow_add,
        add_neg_cancel, zpow_zero, Units.val_one, one_mul]
  · rw [hcn]
    simp [P]
  · simp [P, hone n l hl, seriesPairing, hBQ, hΛQ, m]

end IdealTriangulation

end Canon
