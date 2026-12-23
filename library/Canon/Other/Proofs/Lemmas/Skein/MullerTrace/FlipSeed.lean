import Canon.Other.Proofs.Lemmas.Manifold.IdealTriangulation.BoundaryVertices
import Canon.Other.Proofs.Lemmas.Manifold.IdealTriangulation.FlipGluing
import Canon.Other.Proofs.Lemmas.Skein.MullerTrace.SeedModel
import Canon.Other.Proofs.Lemmas.Skein.Triangulation.FlipMutation

/-!
# The exchange relation of two diagonals is a mutation

The two products of the links on the diagonals of a quadrilateral are combinations of the two
products of opposite sides. In a skew field with a seed of the triangulation this says that the
class of the new diagonal is the sum of the two monomials of the exchange relation: the powers of
`q^(1/2)` are found over `ℤ[q^(±1/2)]`, where they can be read off. So the mutated seed models the
flipped triangulation.

## Main results

* `Canon.IdealTriangulation.ExchangeLinks.map_eq_exchangeSum`;
* `Canon.IdealTriangulation.IsSeedModel.mutate`.
-/

noncomputable section

open scoped LaurentPolynomial
open Matrix

namespace Canon

namespace QuantumSeed

variable {ι : Type*} [DecidableEq ι] [Fintype ι] {ex : Finset ι}
  {k : Type*} [CommRing k] {v : kˣ} {F : Type*} [DivisionRing F] [Algebra k F]
  (S : QuantumSeed v F ex)

/-- A right factor is found from a product with a monomial that is a sum of two products of two
monomials. -/
lemma eq_of_M_mul_eq (e α β γ δ : ι → ℤ) {p q : ℤ} {y : F}
    (h : S.M e * y = ((v ^ p : kˣ) : k) • (S.M β * S.M δ) +
      ((v ^ q : kˣ) : k) • (S.M α * S.M γ)) :
    y = ((v ^ (p + S.pairing β δ - S.pairing e (β + δ)) : kˣ) : k) • S.M (β + δ - e) +
      ((v ^ (q + S.pairing α γ - S.pairing e (α + γ)) : kˣ) : k) • S.M (α + γ - e) := by
  refine mul_left_cancel₀ (S.M_ne_zero e) (h.trans ?_)
  simp only [mul_add, mul_smul_comm, M_mul_M, units_zpow_smul_smul, add_sub_cancel,
    pairing_sub_right, pairing_self, sub_zero, sub_add_cancel]

/-- Combinations of two different monomials agree only when their coefficients do. -/
lemma eq_and_eq_of_smul_add_eq {x y : ι → ℤ} (hxy : x ≠ y) {a b c d : k}
    (h : a • S.M x + b • S.M y = c • S.M x + d • S.M y) : a = c ∧ b = d := by
  have hli : LinearIndependent k ![S.M x, S.M y] := by
    have h' := S.linearIndependent_M.comp ![x, y] (by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all [eq_comm])
    convert h' using 1
    ext i
    fin_cases i <;> rfl
  exact hli.eq_of_pair h

/-- For a unit without torsion, the exponents in the relations between the products of two
diagonals and those of opposite sides are given by the compatibility matrix. -/
lemma exponents_of_exchange (hv : Function.Injective fun n : ℤ => v ^ n) (e α β γ δ : ι → ℤ)
    (hne : β + δ ≠ α + γ) {τ s₁ s₂ : ℤ} {y : F}
    (hxy : S.M e * y = ((v ^ (τ + 2 - s₂) : kˣ) : k) • (S.M β * S.M δ) +
      ((v ^ (τ - 2 - s₁) : kˣ) : k) • (S.M α * S.M γ))
    (hyx : y * S.M e = ((v ^ (-τ + 2 - s₁) : kˣ) : k) • (S.M α * S.M γ) +
      ((v ^ (-τ - 2 - s₂) : kˣ) : k) • (S.M β * S.M δ))
    (hαγ : S.M α * S.M γ = ((v ^ (2 * s₁) : kˣ) : k) • (S.M γ * S.M α))
    (hβδ : S.M β * S.M δ = ((v ^ (2 * s₂) : kˣ) : k) • (S.M δ * S.M β)) :
    S.pairing α γ = s₁ ∧ S.pairing β δ = s₂ ∧
      S.pairing e (α + γ) = τ - 2 ∧ S.pairing e (β + δ) = τ + 2 := by
  have twist : ∀ a b : ι → ℤ, ∀ s : ℤ,
      S.M a * S.M b = ((v ^ (2 * s) : kˣ) : k) • (S.M b * S.M a) → S.pairing a b = s := by
    intro a b s h
    rw [S.M_mul_comm a b, M_mul_M, units_zpow_smul_smul, units_zpow_smul_smul] at h
    have := hv (S.zpow_eq_of_smul_M_eq h)
    omega
  have h₁ := twist α γ s₁ hαγ
  have h₂ := twist β δ s₂ hβδ
  rw [S.eq_of_M_mul_eq e α β γ δ hxy] at hyx
  simp only [add_mul, smul_mul_assoc, M_mul_M, units_zpow_smul_smul, sub_add_cancel,
    pairing_sub_left, pairing_self, sub_zero] at hyx
  rw [add_comm (_ • S.M (α + γ)) (_ • S.M (β + δ))] at hyx
  obtain ⟨hp, hq⟩ := S.eq_and_eq_of_smul_add_eq hne hyx
  have hp' := hv (Units.ext hp)
  have hq' := hv (Units.ext hq)
  rw [S.pairing_comm (β + δ) e] at hp'
  rw [S.pairing_comm (α + γ) e] at hq'
  exact ⟨h₁, h₂, by omega, by omega⟩

end QuantumSeed

namespace IdealTriangulation

open MarkedSurface

variable {S : MarkedSurface} {T : IdealTriangulation S}

/-- Links on the sides and the two diagonals of the quadrilateral of two faces with a common edge,
`X` on the edge and `Y` crossing it, whose products have the form of the crossing relation. -/
structure ExchangeLinks (T : IdealTriangulation S) (f₁ : Fin T.numFaces) (k₁ : Fin 3)
    (f₂ : Fin T.numFaces) (k₂ : Fin 3) (X Y A B C D : Link S) (τ σ₁ σ₂ : ℤ) : Prop where
  isEdgeLink_diagonal : T.IsEdgeLink (T.side f₁ k₁) X
  isEdgeLink_northEast : T.IsEdgeLink (T.side f₁ (k₁ + 1)) A
  isEdgeLink_northWest : T.IsEdgeLink (T.side f₁ (k₁ + 2)) B
  isEdgeLink_southWest : T.IsEdgeLink (T.side f₂ (k₂ + 1)) C
  isEdgeLink_southEast : T.IsEdgeLink (T.side f₂ (k₂ + 2)) D
  relations : ∀ (R : Type) [CommRing R] (v : Rˣ),
    let m := MullerAlgebra.mk R v (S := S)
    m X * m Y = ((v ^ (τ + 2 - σ₂) : Rˣ) : R) • (m B * m D) +
        ((v ^ (τ - 2 - σ₁) : Rˣ) : R) • (m A * m C) ∧
      m Y * m X = ((v ^ (-τ + 2 - σ₁) : Rˣ) : R) • (m A * m C) +
        ((v ^ (-τ - 2 - σ₂) : Rˣ) : R) • (m B * m D) ∧
      m A * m C = ((v ^ (2 * σ₁) : Rˣ) : R) • (m C * m A) ∧
      m B * m D = ((v ^ (2 * σ₂) : Rˣ) : R) • (m D * m B)

variable {f₁ f₂ : Fin T.numFaces} {k₁ k₂ : Fin 3}

/-- The sides of the quadrilateral of two faces make a square of the gluing. -/
lemma isSquare_of_side_eq (hne : f₁ ≠ f₂) (h : T.side f₁ k₁ = T.side f₂ k₂) :
    T.gluing.IsSquare (T.side f₁ k₁) (T.side f₂ (k₂ + 1)) (T.side f₁ (k₁ + 2))
      (T.side f₁ (k₁ + 1)) (T.side f₂ (k₂ + 2)) := by
  refine ⟨f₁, f₂, hne, ⟨2 - k₁, fun n => ?_⟩, ⟨2 - k₂, fun n => ?_⟩⟩
  · obtain ⟨d, rfl⟩ : ∃ d, n = k₁ + d := ⟨n - k₁, (add_sub_cancel k₁ n).symm⟩
    rw [show k₁ + d + (2 - k₁) = d + 2 by abel]
    fin_cases d <;> simp [gluing]
  · obtain ⟨d, rfl⟩ : ∃ d, n = k₂ + d := ⟨n - k₂, (add_sub_cancel k₂ n).symm⟩
    rw [show k₂ + d + (2 - k₂) = d + 2 by abel]
    fin_cases d <;> simp [gluing, h]

/-- The exponents of the exchange relation at a diagonal of a quadrilateral. -/
lemma exchange_exponents_eq (hb : S.BoundaryMarked) {k : Type*} [CommRing k] {v : kˣ}
    {D : Type*} [DivisionRing D] [Algebra k D] {Q : QuantumSeed v D T.gluing.interiorEdges}
    (hQB : Q.B = T.gluing.clusterExchangeMatrix) (hne : f₁ ≠ f₂)
    (h : T.side f₁ k₁ = T.side f₂ k₂) (i : T.gluing.interiorEdges)
    (hi : (i : Fin T.numEdges) = T.side f₁ k₁) :
    Q.exchangePos i = Pi.single (T.side f₁ (k₁ + 2)) 1 + Pi.single (T.side f₂ (k₂ + 2)) 1 -
        Pi.single (T.side f₁ k₁) 1 ∧
      Q.exchangeNeg i = Pi.single (T.side f₁ (k₁ + 1)) 1 + Pi.single (T.side f₂ (k₂ + 1)) 1 -
        Pi.single (T.side f₁ k₁) 1 := by
  classical
  have hsq := T.isSquare_of_side_eq hne h
  obtain ⟨hjk, hjm, hlk, hlm⟩ := hsq.sides_ne (T.not_transGen_nextCorner hb)
  obtain ⟨i, hmem⟩ := i
  subst hi
  have hB : ∀ g, Q.B g ⟨_, hmem⟩ = T.gluing.skewAdjacency (T.side f₁ k₁) g := fun g => by
    rw [hQB]
    simp [TriangleGluing.clusterExchangeMatrix, TriangleGluing.skewAdjacency]
  constructor <;>
  · funext g
    simp only [QuantumSeed.exchangePos, QuantumSeed.exchangeNeg, Pi.add_apply, Pi.sub_apply,
      Pi.neg_apply, Pi.single_apply, hB, TriangleGluing.skewAdjacency_row_of_square hsq]
    have e := fun (a b : Fin T.numEdges) (hab : a ≠ b) => fun (ha : a = g) (hb' : b = g) =>
      hab (ha.trans hb'.symm)
    have := e _ _ hjk; have := e _ _ hjm; have := e _ _ hlk; have := e _ _ hlm
    simp only [eq_comm (b := g)]
    split_ifs <;> simp_all

namespace ExchangeLinks

variable {X Y A B C D' : Link S} {τ σ₁ σ₂ : ℤ}
  (hE : T.ExchangeLinks f₁ k₁ f₂ k₂ X Y A B C D' τ σ₁ σ₂)
include hE

/-- The relations read in a skew field with a seed of the triangulation. -/
lemma map_relations {k : Type} [CommRing k] {v : kˣ} {D : Type*} [DivisionRing D] [Algebra k D]
    {ι : MullerAlgebra S k v →ₐ[k] D} {Q : QuantumSeed v D T.gluing.interiorEdges}
    (hQ : T.IsTriangulationSeed ι Q) :
    let M := fun i => Q.M (Pi.single i 1)
    let y := ι (MullerAlgebra.mk k v Y)
    M (T.side f₁ k₁) * y =
        ((v ^ (τ + 2 - σ₂) : kˣ) : k) • (M (T.side f₁ (k₁ + 2)) * M (T.side f₂ (k₂ + 2))) +
          ((v ^ (τ - 2 - σ₁) : kˣ) : k) • (M (T.side f₁ (k₁ + 1)) * M (T.side f₂ (k₂ + 1))) ∧
      y * M (T.side f₁ k₁) =
        ((v ^ (-τ + 2 - σ₁) : kˣ) : k) • (M (T.side f₁ (k₁ + 1)) * M (T.side f₂ (k₂ + 1))) +
          ((v ^ (-τ - 2 - σ₂) : kˣ) : k) • (M (T.side f₁ (k₁ + 2)) * M (T.side f₂ (k₂ + 2))) ∧
      M (T.side f₁ (k₁ + 1)) * M (T.side f₂ (k₂ + 1)) =
        ((v ^ (2 * σ₁) : kˣ) : k) • (M (T.side f₂ (k₂ + 1)) * M (T.side f₁ (k₁ + 1))) ∧
      M (T.side f₁ (k₁ + 2)) * M (T.side f₂ (k₂ + 2)) =
        ((v ^ (2 * σ₂) : kˣ) : k) • (M (T.side f₂ (k₂ + 2)) * M (T.side f₁ (k₁ + 2))) := by
  simp only [(hQ.2.2.2 _).2 _ hE.isEdgeLink_diagonal, (hQ.2.2.2 _).2 _ hE.isEdgeLink_northEast,
    (hQ.2.2.2 _).2 _ hE.isEdgeLink_northWest, (hQ.2.2.2 _).2 _ hE.isEdgeLink_southWest,
    (hQ.2.2.2 _).2 _ hE.isEdgeLink_southEast]
  obtain ⟨h₁, h₂, h₃, h₄⟩ := hE.relations k v
  simp only [← map_mul, ← map_smul, ← map_add]
  exact ⟨congrArg ι h₁, congrArg ι h₂, congrArg ι h₃, congrArg ι h₄⟩

/-- **The exchange relation**: in a skew field with a seed of the triangulation the class of the
new diagonal is the sum of the two monomials of the exchange relation, if the triangulation has a
seed over `ℤ[q^(±1/2)]` as well. -/
theorem map_eq_exchangeSum (hne : f₁ ≠ f₂) (h : T.side f₁ k₁ = T.side f₂ k₂)
    {D₀ : Type*} [DivisionRing D₀] [Algebra ℤ[T;T⁻¹] D₀]
    {ι₀ : MullerAlgebra S ℤ[T;T⁻¹] halfVariable →ₐ[ℤ[T;T⁻¹]] D₀}
    {Q₀ : QuantumSeed halfVariable D₀ T.gluing.interiorEdges}
    (hQ₀ : T.IsTriangulationSeed ι₀ Q₀)
    {k : Type} [CommRing k] {v : kˣ} {D : Type*} [DivisionRing D] [Algebra k D]
    {ι : MullerAlgebra S k v →ₐ[k] D} {Q : QuantumSeed v D T.gluing.interiorEdges}
    (hQ : T.IsTriangulationSeed ι Q) (i : T.gluing.interiorEdges)
    (hi : (i : Fin T.numEdges) = T.side f₁ k₁) :
    ι (MullerAlgebra.mk k v Y) = Q.exchangeSum i := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := hE.map_relations hQ₀
  set e : Fin T.numEdges → ℤ := Pi.single (T.side f₁ k₁) 1
  set a : Fin T.numEdges → ℤ := Pi.single (T.side f₁ (k₁ + 1)) 1
  set b : Fin T.numEdges → ℤ := Pi.single (T.side f₁ (k₁ + 2)) 1
  set c : Fin T.numEdges → ℤ := Pi.single (T.side f₂ (k₂ + 1)) 1
  set d : Fin T.numEdges → ℤ := Pi.single (T.side f₂ (k₂ + 2)) 1
  obtain ⟨hpos₀, hneg₀⟩ := T.exchange_exponents_eq hQ₀.1 hQ₀.2.1 hne h i hi
  obtain ⟨hpos, hneg⟩ := T.exchange_exponents_eq hQ.1 hQ.2.1 hne h i hi
  have hac : b + d ≠ a + c := fun H => Q₀.exchangePos_ne_exchangeNeg i (by rw [hpos₀, hneg₀, H])
  obtain ⟨ha, hb', hn, hp⟩ :=
    Q₀.exponents_of_exchange halfVariable_zpow_injective e a b c d hac h₁ h₂ h₃ h₄
  have hpair : ∀ α β, Q.pairing α β = Q₀.pairing α β := fun α β => by
    simp only [QuantumSeed.pairing, hQ.2.2.1, hQ₀.2.2.1]
  rw [Q.eq_of_M_mul_eq e a b c d (hE.map_relations hQ).1, hpair, hpair, hpair, hpair, ha, hb', hn,
    hp, sub_add_cancel, sub_add_cancel, sub_self, sub_self, QuantumSeed.units_zpow_zero_smul,
    QuantumSeed.units_zpow_zero_smul, Q.exchangeSum_eq, hpos, hneg]

end ExchangeLinks

/-- When the flipped diagonal carries the exchange sum, the mutated seed of a triangulation has
the variables of the seed of its flip. -/
lemma IsTriangulationSeed.single_mutate_eq {k : Type*} [CommRing k] {v : kˣ} {D : Type*}
    [DivisionRing D] [Algebra k D] {ι : MullerAlgebra S k v →ₐ[k] D}
    {P : QuantumSeed v D T.gluing.interiorEdges} (hP : T.IsTriangulationSeed ι P)
    {T' : IdealTriangulation S} {P' : QuantumSeed v D T'.gluing.interiorEdges}
    (hP' : T'.IsTriangulationSeed ι P') (hn : T.numEdges = T'.numEdges) {i : Fin T.numEdges}
    (hedge : ∀ j, j ≠ i → T'.edge (Fin.cast hn j) = T.edge j) {Y : Link S}
    (hY : T'.IsEdgeLink (Fin.cast hn i) Y) (hi : i ∈ T.gluing.interiorEdges)
    (hs : ι (MullerAlgebra.mk k v Y) = P.exchangeSum ⟨i, hi⟩) (j : Fin T.numEdges) :
    P'.M (Pi.single (finCongr hn j) 1) = (P.mutate ⟨i, hi⟩).M (Pi.single j 1) := by
  rcases eq_or_ne j i with rfl | hj
  · rw [(P.isMutationAt_mutate ⟨j, hi⟩).clusterRelation, ← QuantumSeed.exchangeSum_eq, ← hs]
    exact (hP'.2.2.2 _).2 Y hY
  · obtain ⟨L, hL⟩ := (hP.2.2.2 j).1
    rw [(P.isMutationAt_mutate ⟨i, hi⟩).eq_of_apply_eq_zero _ (by simp [Ne.symm hj]),
      (hP.2.2.2 j).2 L hL]
    refine (hP'.2.2.2 _).2 L ?_
    unfold IsEdgeLink at hL ⊢
    simpa [hedge j hj] using hL

namespace IsSeedModel

/-- The mutation of a model of a triangulation models its flip, when triangulations have seeds in
the skew field and over `ℤ[q^(±1/2)]` and the new diagonal carries the exchange sum. -/
theorem mutate {k : Type*} [CommRing k] {v : kˣ} {D : Type*} [DivisionRing D] [Algebra k D]
    {κ : Type*} [DecidableEq κ] [Fintype κ] {ex : Finset κ} {σ : Fin T.numEdges ≃ κ}
    {ι : MullerAlgebra S k v →ₐ[k] D} {Q : QuantumSeed v D ex} (hm : T.IsSeedModel ι σ Q)
    {D₀ : Type*} [DivisionRing D₀] [Algebra ℤ[T;T⁻¹] D₀]
    {ι₀ : MullerAlgebra S ℤ[T;T⁻¹] halfVariable →ₐ[ℤ[T;T⁻¹]] D₀}
    {T' : IdealTriangulation S} {i : Fin T.numEdges} (hflip : T.IsFlip T' i)
    (hn : T.numEdges = T'.numEdges)
    (hedge : ∀ j, j ≠ i → T'.edge (Fin.cast hn j) = T.edge j)
    {Q₁ : QuantumSeed v D T.gluing.interiorEdges} (h₁ : T.IsTriangulationSeed ι Q₁)
    {Q₁' : QuantumSeed v D T'.gluing.interiorEdges} (h₁' : T'.IsTriangulationSeed ι Q₁')
    {Q₀ : QuantumSeed halfVariable D₀ T.gluing.interiorEdges} (h₀ : T.IsTriangulationSeed ι₀ Q₀)
    {Q₀' : QuantumSeed halfVariable D₀ T'.gluing.interiorEdges}
    (h₀' : T'.IsTriangulationSeed ι₀ Q₀') {Y : Link S} (hY : T'.IsEdgeLink (Fin.cast hn i) Y)
    (hi : i ∈ T.gluing.interiorEdges)
    (hsum : ι (MullerAlgebra.mk k v Y) = Q₁.exchangeSum ⟨i, hi⟩)
    (hsum₀ : ι₀ (MullerAlgebra.mk _ _ Y) = Q₀.exchangeSum ⟨i, hi⟩) :
    T'.IsSeedModel ι ((finCongr hn.symm).trans σ) (Q.mutate ⟨σ i, (hm.mem_iff i).2 hi⟩) := by
  obtain ⟨hn', hG⟩ := hflip.gluing_isFlip
  set e : Fin T.numEdges ≃ Fin T'.numEdges := finCongr hn
  have hint : ∀ j, j ∈ T.gluing.interiorEdges ↔ e j ∈ T'.gluing.interiorEdges := fun j => by
    rw [← hG.interiorEdges_eq]
    simp [TriangleGluing.interiorEdges, TriangleGluing.IsInteriorEdge, TriangleGluing.incidences,
      TriangleGluing.relabel, e, finCongr, Fin.ext_iff]
  have hΛ₀ := QuantumSeed.compatibilityMatrix_eq_of_single halfVariable_zpow_injective
    (Q₀.mutate ⟨i, hi⟩) Q₀' e
    (h₀.single_mutate_eq h₀' hn hedge hY hi hsum₀)
  have hrel₁ := (hm.haveRelabelledMatrices h₁).mutate ⟨i, hi⟩ ((hm.mem_iff i).2 hi)
  have hrel₀ := (hm.haveRelabelledMatrices h₀).mutate ⟨i, hi⟩ ((hm.mem_iff i).2 hi)
  refine ⟨fun j => ?_, fun j l hl => ?_, fun j l => ?_, fun j L hL => ?_⟩ <;>
    obtain ⟨j, rfl⟩ := e.surjective j <;>
    simp only [Equiv.trans_apply, show ∀ x, finCongr hn.symm (e x) = x from fun x => Fin.ext rfl]
  · exact (hm.mem_iff j).trans (hint j)
  · obtain ⟨l, hl'⟩ := l
    obtain ⟨l, rfl⟩ := e.surjective l
    refine (hrel₁.exchangeMatrix_eq j ⟨l, (hint l).2 hl'⟩ _).trans ?_
    change mutateExchangeMatrix Q₁.B _ j _ = _
    rw [h₁.2.1, ← hG.clusterExchangeMatrix_eq (T.not_transGen_nextCorner h₁.1) j
      ⟨l, hG.interiorEdges_eq.symm ▸ (hint l).2 hl'⟩]
    simp only [TriangleGluing.clusterExchangeMatrix, TriangleGluing.skewAdjacency_relabel]
    congr 1
  · obtain ⟨l, rfl⟩ := e.surjective l
    rw [show finCongr hn.symm (e l) = l from Fin.ext rfl]
    exact (hrel₀.compatibilityMatrix_eq j l).trans ((hΛ₀ j l).symm.trans (by rw [h₀'.2.2.1]))
  · have hM : ∀ x, (Q.mutate ⟨σ i, (hm.mem_iff i).2 hi⟩).M (Pi.single (σ x) 1) =
        (Q₁.mutate ⟨i, hi⟩).M (Pi.single x 1) := fun x => by
      rcases eq_or_ne x i with rfl | hx
      · rw [(QuantumSeed.isMutationAt_mutate Q ⟨σ x, (hm.mem_iff x).2 hi⟩).clusterRelation,
          (QuantumSeed.isMutationAt_mutate Q₁ ⟨x, hi⟩).clusterRelation,
          (hm.haveRelabelledMatrices h₁).exchangePos_eq ⟨x, hi⟩ ((hm.mem_iff x).2 hi),
          (hm.haveRelabelledMatrices h₁).exchangeNeg_eq ⟨x, hi⟩ ((hm.mem_iff x).2 hi),
          (hm.haveRelabelledMatrices h₁).M_eq (hm.single_eq h₁),
          (hm.haveRelabelledMatrices h₁).M_eq (hm.single_eq h₁)]
      · rw [(QuantumSeed.isMutationAt_mutate _ _).eq_of_apply_eq_zero _ (by simp [hx]),
          (QuantumSeed.isMutationAt_mutate _ _).eq_of_apply_eq_zero _ (by simp [hx]),
          hm.single_eq h₁]
    rw [hM, ← h₁.single_mutate_eq h₁' hn hedge hY hi hsum j]
    exact (h₁'.2.2.2 _).2 L hL

end IsSeedModel

end IdealTriangulation

end Canon

end
