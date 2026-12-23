/-
The principal graphs are invariants of standard invariants and are exchanged by duality.
-/
import Canon.Lemmas.SmallIndexSubfactors.Foundations.IsoInvariance
import Canon.Lemmas.SmallIndexSubfactors.Foundations.Reduction
import Canon.Lemmas.Subfactor.ADE.ArmCount
import Canon.Subfactor.SmallIndex.Proofs.DualRealisation
import Canon.Subfactor.SmallIndex.Proofs.Foundations.GraphTransport
import Canon.Subfactor.SmallIndex.Proofs.StandardInvariant

/-!
# Graphs separate standard invariants

Inclusions with isomorphic standard invariants have the same principal graphs and the same dual
principal graphs; inclusions with dual standard invariants exchange them. So the two graphs tell
the models of one index apart.

## Main results

* `FarTopology.Subfactor.isPrincipalGraph_congr`
* `FarTopology.Subfactor.isPrincipalGraph_of_haveDual`
* `FarTopology.Subfactor.isDualPrincipalGraph_congr`
* `FarTopology.Subfactor.card_eq_of_haveIsomorphic`
-/

open SmallIndexSubfactors

namespace FarTopology.Subfactor

open _root_.Subfactor

universe u v w x y

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {K : Type v} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  {N M : VonNeumannAlgebra H} {P Q : VonNeumannAlgebra K}

/-- The lattice of a dual is the dual lattice. -/
theorem isomorphic_dual_of_isDual {𝔄 : Type x} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄]
    [StarModule ℂ 𝔄] {𝔅 : Type y} [Ring 𝔅] [StarRing 𝔅] [Algebra ℂ 𝔅] [StarModule ℂ 𝔅]
    {L : LambdaLattice 𝔄} {L' : LambdaLattice 𝔅}
    (h : L.toCommutingSquareLattice.IsDual L'.toCommutingSquareLattice) :
    L'.Isomorphic L.dual := by
  rw [← LambdaLattice.isomorphic_toCommutingSquareLattice_iff]
  obtain ⟨ψ, hψ, hmem, hsurj, he, hR, hL⟩ := h
  have hto : ∀ x, ψ x ∈ L.dualCarrier := fun x => by
    obtain ⟨n, hn⟩ := L'.exists_mem_alg x
    exact ⟨n + 1, (hmem 0 n x).1 hn⟩
  let f : 𝔅 →⋆ₐ[ℂ] L.dualCarrier :=
    { toFun := fun x => ⟨ψ x, hto x⟩
      map_one' := Subtype.ext (map_one ψ)
      map_mul' := fun x y => Subtype.ext (map_mul ψ x y)
      map_zero' := Subtype.ext (map_zero ψ)
      map_add' := fun x y => Subtype.ext (map_add ψ x y)
      commutes' := fun c => Subtype.ext (AlgHomClass.commutes ψ c)
      map_star' := fun x => Subtype.ext (map_star ψ x) }
  have hbij : Function.Bijective f := by
    refine ⟨fun x y hxy => hψ (congrArg Subtype.val hxy), fun y => ?_⟩
    obtain ⟨n, hn⟩ := y.2
    obtain ⟨x, hx⟩ := hsurj 0 n _ (L.alg_mono 1 n 1 (n + 1) le_rfl (by omega) hn)
    exact ⟨x, Subtype.ext hx⟩
  let φ : 𝔅 ≃⋆ₐ[ℂ] L.dualCarrier := StarAlgEquiv.ofBijective f hbij
  rw [LambdaLattice.isomorphic_toCommutingSquareLattice_iff]
  have halg : ∀ i j x, x ∈ L'.alg i j ↔ φ x ∈ L.dual.alg i j := fun i j x => hmem i j x
  refine LambdaLattice.map_eq_of_forall_mem_iff φ halg (fun j => ?_) ▸ L'.isomorphic_map φ
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · rw [L'.e_zero, L.dual.e_zero, map_zero]
  · exact Subtype.ext ((he j hj).trans (L.dual_e hj).symm)

/-- Isomorphic λ-lattices have isomorphic principal graphs. -/
theorem principalGraph_isomorphic_of_isomorphic {𝔄 : Type x} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄]
    [StarModule ℂ 𝔄] {𝔅 : Type y} [Ring 𝔅] [StarRing 𝔅] [Algebra ℂ 𝔅] [StarModule ℂ 𝔅]
    {L : LambdaLattice 𝔄} {L' : LambdaLattice 𝔅} (h : L.Isomorphic L') :
    L.principalGraph.Isomorphic L'.principalGraph := by
  obtain ⟨σ, hbase, hσ⟩ := exists_wgraph_equiv h
  exact ⟨σ, hbase, fun v => (hσ v).2.2⟩

/-- **Principal graphs are invariants of the standard invariant.** -/
theorem isPrincipalGraph_congr (hext : IsExtremal N M)
    (h : HaveIsomorphicStandardInvariants N M P Q) {V : Type w} (Γ : PointedGraph V) :
    N.IsPrincipalGraph M Γ ↔ P.IsPrincipalGraph Q Γ := by
  obtain ⟨𝔄, _, _, _, _, L, -, hL, -⟩ := exists_lambdaLattice_of_isExtremal hext
  obtain ⟨𝔅, _, _, _, _, L', -, hL', -⟩ :=
    exists_lambdaLattice_of_isExtremal ((isExtremal_congr h).1 hext)
  have e := principalGraph_isomorphic_of_isomorphic ((haveIsomorphic_iff hL hL').1 h)
  rw [isPrincipalGraph_iff_lattice hL, isPrincipalGraph_iff_lattice hL']
  exact ⟨fun g => isomorphic_trans g e, fun g => isomorphic_trans g (isomorphic_symm e)⟩

/-- **Duality exchanges the graphs**: the dual principal graph is the principal graph of an
inclusion with the dual standard invariant. -/
theorem isPrincipalGraph_of_haveDual (hext : IsExtremal N M)
    (h : HaveDualStandardInvariants N M P Q) {V : Type w} (Γ : PointedGraph V) :
    P.IsPrincipalGraph Q Γ ↔ N.IsDualPrincipalGraph M Γ := by
  obtain ⟨𝔄, _, _, _, _, L, -, hL, -⟩ := exists_lambdaLattice_of_isExtremal hext
  obtain ⟨𝔅, _, _, _, _, L', -, hL', -⟩ :=
    exists_lambdaLattice_of_isExtremal (isExtremal_of_haveDual h hext)
  have e := principalGraph_isomorphic_of_isomorphic
    (isomorphic_dual_of_isDual ((haveDual_iff hL hL').1 h))
  rw [isPrincipalGraph_iff_lattice hL', isDualPrincipalGraph_iff_lattice hL]
  exact ⟨fun g => isomorphic_trans g e, fun g => isomorphic_trans g (isomorphic_symm e)⟩

/-- **Dual principal graphs are invariants of the standard invariant.** -/
theorem isDualPrincipalGraph_congr (hirr : IsIrreducible N M) (hext : IsExtremal N M)
    (h : HaveIsomorphicStandardInvariants N M P Q) {V : Type w} (Γ : PointedGraph V) :
    N.IsDualPrincipalGraph M Γ ↔ P.IsDualPrincipalGraph Q Γ := by
  obtain ⟨R, S, hR, hS, -, hidx, hd⟩ :=
    exists_haveDualStandardInvariants hext.1 hext.2.1 hirr hext.2.2.2.1
  rw [← isPrincipalGraph_of_haveDual hext hd,
    ← isPrincipalGraph_of_haveDual ((isExtremal_congr h).1 hext)
      (haveDual_congr hd h (haveIsomorphic_refl hR hS (isExtremal_of_haveDual hd hext).2.2.1
        (hidx.trans_ne hext.2.2.2.1)))]

/-- Inclusions with the same standard invariant have principal graphs of one size. -/
theorem card_eq_of_haveIsomorphic (hext : IsExtremal N M)
    (h : HaveIsomorphicStandardInvariants N M P Q) {V : Type w} {W : Type x} {Γ : PointedGraph V}
    {Δ : PointedGraph W} (hΓ : N.IsPrincipalGraph M Γ) (hΔ : P.IsPrincipalGraph Q Δ) :
    Nat.card V = Nat.card W := by
  obtain ⟨𝔅, _, _, _, _, L', -, hL', -⟩ :=
    exists_lambdaLattice_of_isExtremal ((isExtremal_congr h).1 hext)
  obtain ⟨σ, -⟩ := isomorphic_trans ((isPrincipalGraph_iff_lattice hL').1
    ((isPrincipalGraph_congr hext h Γ).1 hΓ))
    (isomorphic_symm ((isPrincipalGraph_iff_lattice hL').1 hΔ))
  exact Nat.card_congr σ

end FarTopology.Subfactor
