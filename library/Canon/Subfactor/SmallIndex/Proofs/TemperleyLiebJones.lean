import Canon.Lemmas.SmallIndexSubfactors.CatalanWalks
import Canon.Lemmas.SmallIndexSubfactors.Foundations.Reduction
import Canon.Lemmas.SmallIndexSubfactors.TemperleyLiebJones
import Canon.Subfactor.ADE.Proofs.Shapes
import Canon.Subfactor.SmallIndex.Proofs.StandardInvariant

/-!
# Temperley–Lieb–Jones inclusions and the principal graph `A∞`

The dimensions of the algebras `A 0 k` of the standard invariant are the numbers of closed walks
in the principal graph. So at index at least `4` the standard invariant is Temperley–Lieb–Jones
exactly when these are the Catalan numbers, that is, exactly when the principal graph is `A∞`.

## Main results

* `SmallIndexSubfactors.isTemperleyLiebJones_iff_isPrincipalGraph`: the equivalence.
-/

open Module
open VonNeumannAlgebra (jonesIndex)

namespace SmallIndexSubfactors

universe u

open Subfactor

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {N M : VonNeumannAlgebra H}

/-- The dimensions of the algebras `A 0 k` of the standard invariant are the numbers of closed
walks in the principal graph. -/
theorem finrank_alg_eq_walkCount {𝔄 : Type*} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄]
    [StarModule ℂ 𝔄] {G : CommutingSquareLattice 𝔄} (h : IsStandardInvariant N M G) {V : Type*}
    {Γ : PointedGraph V} (hΓ : N.IsPrincipalGraph M Γ) (k : ℕ) :
    finrank ℂ (G.alg 0 k) = Γ.walkCount (2 * k) Γ.base := by
  obtain ⟨-, B, _, _, _, _, T, e, tr, hT, φ, hφ, -⟩ := h
  rw [← Tower.finrank_relativeCommutant_eq_walkCount hT hΓ.2.2.2.2 k]
  have hU : ∀ z, z ∈ relativeCommutant (T 0) (T k) →
      z ∈ (⨆ j, relativeCommutant (T 0) (T j) : StarSubalgebra ℂ B) := fun z hz =>
    le_iSup (fun j => relativeCommutant (T 0) (T j)) k hz
  refine LinearEquiv.finrank_eq
    { toFun := fun y => ⟨φ y, (hφ 0 k y).1 y.2⟩
      map_add' := fun y z => Subtype.ext (by simp)
      map_smul' := fun c y => Subtype.ext (by simp)
      invFun := fun z => ⟨φ.symm ⟨z, hU z z.2⟩, (hφ 0 k _).2 (by
        rw [φ.apply_symm_apply]; exact z.2)⟩
      left_inv := fun y => Subtype.ext (φ.symm_apply_apply y.1)
      right_inv := fun z => Subtype.ext (by simp) }

/-- **Temperley–Lieb–Jones means `A∞`.** At index at least `4` the standard invariant of an
inclusion of factors of type II₁ of finite index is Temperley–Lieb–Jones exactly when the
principal graph is `A∞`. -/
theorem isTemperleyLiebJones_iff_isPrincipalGraph (hN : N.IsIIOneFactor) (hM : M.IsIIOneFactor)
    (hNM : N ≤ M) (hfin : jonesIndex N M ≠ ⊤) (h4 : 4 ≤ jonesIndex N M) :
    IsTemperleyLiebJones N M ↔ N.IsPrincipalGraph M PointedGraph.dynkinAInfty := by
  have key : ∀ {𝔄 : Type} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄]
      {G : CommutingSquareLattice 𝔄}, IsStandardInvariant N M G → IsIrreducible N M →
      ∃ L : LambdaLattice 𝔄, L.toCommutingSquareLattice = G ∧ 2 ≤ L.modulus := by
    intro 𝔄 _ _ _ _ G hG hirr
    obtain ⟨L, rfl⟩ := G.exists_toCommutingSquareLattice_eq_iff.2
      ((isExtremal_iff hG).1 (isExtremal_of_isIrreducible hirr hN hM hfin))
    refine ⟨L, rfl, ?_⟩
    rw [jonesIndex_eq_modulus_sq hG, show (4 : ENNReal) = ENNReal.ofReal 4 by
      rw [ENNReal.ofReal_ofNat], ENNReal.ofReal_le_ofReal_iff (sq_nonneg _)] at h4
    change (2 : ℝ) ≤ L.toCommutingSquareLattice.modulus
    nlinarith [L.toCommutingSquareLattice.modulus_pos]
  obtain ⟨V, Γ, hΓ⟩ := exists_isPrincipalGraph_of_jonesIndex_ne_top hN hM hNM hfin
  constructor
  · intro hTLJ
    have hirr := isIrreducible_of_isTemperleyLiebJones hTLJ
    obtain ⟨𝔄, _, _, _, _, G, hG, hT⟩ := hTLJ
    obtain ⟨L, rfl, hd⟩ := key hG hirr
    have hdim := (isTemperleyLiebJones_iff_finrank L hd).1 hT
    obtain ⟨f, hbase, hadj⟩ := isomorphic_dynkinAInfty_of_walkCount
      (finite_neighbours_of_isPrincipalGraph hN hM hNM hfin hΓ.2.2.2.2)
      (adj_self_of_isPrincipalGraph hΓ.2.2.2.2) (connected_support_of_isPrincipalGraph hΓ)
      (fun k => (finrank_alg_eq_walkCount hG hΓ k).symm.trans (hdim k))
    refine ⟨hN, hM, hNM, hfin, ?_⟩
    have hrel := isPrincipalGraph_relabel hΓ.2.2.2.2 f
    have heq : (⟨fun a b => Γ.adj (f a) (f b), fun _ _ => Γ.adj_comm _ _, f.symm Γ.base⟩ :
        PointedGraph ℕ) = PointedGraph.dynkinAInfty := by
      rw [show f.symm Γ.base = PointedGraph.dynkinAInfty.base by rw [← hbase, f.symm_apply_apply]]
      simp only [hadj]
    rwa [heq] at hrel
  · intro hA
    obtain ⟨𝔄, i₁, i₂, i₃, i₄, G, hG⟩ := exists_standardInvariant hN hM hNM hfin
    have hdim : ∀ k, finrank ℂ (G.alg 0 k) = catalan k := fun k =>
      (finrank_alg_eq_walkCount hG hA k).trans (walkCount_dynkinAInfty_two_mul k)
    have hirr : IsIrreducible N M := (isIrreducible_iff hG).2 (by
      have := G.alg_finite 0 1
      have h1 : finrank ℂ (G.alg 0 1).toSubalgebra = 1 := (hdim 1).trans catalan_one
      exact StarSubalgebra.toSubalgebra_injective (Subalgebra.eq_bot_of_finrank_one h1))
    obtain ⟨L, rfl, hd⟩ := key hG hirr
    exact ⟨𝔄, i₁, i₂, i₃, i₄, _, hG, (isTemperleyLiebJones_iff_finrank L hd).2 hdim⟩

end SmallIndexSubfactors
