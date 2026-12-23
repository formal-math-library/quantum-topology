import Canon.Other.Proofs.Lemmas.Skein.HeightExchange.EndHeights
import Canon.Other.Proofs.Lemmas.Skein.MarkedTrace.ToStated
import Canon.Other.Proofs.Lemmas.Skein.NormalPosition.Colour
import Canon.Other.Proofs.Lemmas.Skein.NormalPosition.CuttingChange
import Canon.Other.Proofs.Lemmas.Skein.QuantumTrace.LeadingTerm.PlusPiece
import Canon.Other.Proofs.Lemmas.Skein.QuantumTrace.LeadingTerm.StateSum
import Canon.Other.Proofs.Skein.QuantumTrace.StatedTrace
import Mathlib.Algebra.MonoidAlgebra.MapDomain

/-!
# The trace of the skein algebra of a marked surface

Links are read as stated tangles with positive signs, over a field with a square root of the
parameter, and sent by the quantum trace into the Chekhov–Fock algebra. Both steps reverse
products. A normal link has the colour sums along the edges as greatest exponent, with a power of
the parameter as coefficient.

## Main results

* `Canon.MarkedSurface.exists_toChekhovFock`
* `Canon.IdealTriangulation.IsQuantumTrace.repr_edgeSum_of_plus`
-/

noncomputable section

open scoped TensorProduct Manifold

namespace Canon

open Skein BasedQuantumTorus MulOpposite

namespace MarkedSurface

variable (S : MarkedSurface) {R K : Type*} [CommRing R] [CommRing K]

/-- A change of coefficients of the skein algebra of a marked surface. -/
theorem exists_mapCoefficients (φ : R →+* K) (A : Rˣ) :
    ∃ c : S.MarkedSkeinAlgebra R A →+* S.MarkedSkeinAlgebra K (Units.map (φ : R →* K) A),
      (∀ (r : R) a, c (r • a) = φ r • c a) ∧
      ∀ α h, c (MarkedSkeinAlgebra.mk R A α h) = MarkedSkeinAlgebra.mk K _ α h := by
  let m := MonoidAlgebra.mapRingHom (S.linkClasses)ᵐᵒᵖ φ
  let q := (RingQuot.mkAlgHom K (S.skeinRelation K (Units.map (φ : R →* K) A))).toRingHom.comp m
  have hv : ∀ α h, q (S.linkVector R α h) = MarkedSkeinAlgebra.mk K _ α h := fun α h => by
    show RingQuot.mkAlgHom K _ (m (S.linkVector R α h)) = RingQuot.mkAlgHom K _ _
    simp [m, linkVector]
  have hs : ∀ (r : R) x, q (r • x) = φ r • q x := fun r x => by
    have h1 : m (r • x) = φ r • m x := by
      induction x using MonoidAlgebra.induction_linear with
      | zero => simp
      | add x y hx hy => simp [smul_add, hx, hy]
      | single g s => simp [m, map_mul]
    show RingQuot.mkAlgHom K _ (m (r • x)) = φ r • RingQuot.mkAlgHom K _ (m x)
    rw [h1, map_smul]
  have hrel : ∀ ⦃a b⦄, S.skeinRelation R A a b → q a = q b := by
    rintro a b (⟨α, αA, αB, h, hA, hB, ht, rfl, rfl⟩ | ⟨β, α, h, h', ht, rfl, rfl⟩)
    · rw [map_add, hs, hs, hv, hv, hv]
      refine (RingQuot.mkAlgHom_rel K (s := S.skeinRelation K (Units.map (φ : R →* K) A))
        (Or.inl ⟨α, αA, αB, h, hA, hB, ht, rfl, rfl⟩)).trans ?_
      simp [MarkedSkeinAlgebra.mk, ← map_inv]
    · rw [hs, hv, hv]
      refine (RingQuot.mkAlgHom_rel K (s := S.skeinRelation K (Units.map (φ : R →* K) A))
        (Or.inr ⟨β, α, h, h', ht, rfl, rfl⟩)).trans ?_
      simp [MarkedSkeinAlgebra.mk, ← map_inv]
  let c : S.MarkedSkeinAlgebra R A →+* S.MarkedSkeinAlgebra K (Units.map (φ : R →* K) A) :=
    RingQuot.lift ⟨q, hrel⟩
  have hc : ∀ x, c (RingQuot.mkAlgHom R (S.skeinRelation R A) x) = q x := fun x => by
    rw [← AlgHom.coe_toRingHom, RingQuot.mkAlgHom_coe]
    exact RingQuot.lift_mkRingHom_apply q hrel x
  refine ⟨c, fun r a => ?_, fun α h => (hc _).trans (hv α h)⟩
  obtain ⟨x, rfl⟩ := RingQuot.mkAlgHom_surjective R (S.skeinRelation R A) a
  exact (congrArg c (map_smul (RingQuot.mkAlgHom R (S.skeinRelation R A)) r x).symm).trans
    ((hc _).trans ((hs r x).trans (congrArg (φ r • ·) (hc x).symm)))

/-- The trace of links: the homomorphism of the skein algebra that sends a link to the quantum
trace of its stated tangle. -/
theorem exists_toChekhovFock {S : MarkedSurface} (T : IdealTriangulation S) {A : Rˣ}
    (φ : R →+* K) {ω : Kˣ} (hω : ω ^ (-2 : ℤ) = Units.map (φ : R →* K) A)
    (g : StatedSkeinAlgebra S.puncturedOrientation ω⁻¹ →ₐ[K] (T.gluing.balancedAlgebra ω)ᵐᵒᵖ) :
    ∃ f : S.MarkedSkeinAlgebra R A →+* T.gluing.ChekhovFockAlgebra ω,
      (∀ (r : R) a, f (r • a) = φ r • f a) ∧
      ∀ α h, f (MarkedSkeinAlgebra.mk R A α h) =
        ((unop (g (StatedSkeinAlgebra.mk S.puncturedOrientation ω⁻¹ α)) :
          T.gluing.balancedAlgebra ω) : T.gluing.ChekhovFockAlgebra ω) := by
  have hu : (ω⁻¹) ^ 2 = Units.map (φ : R →* K) A := by
    rw [← hω, show (-2 : ℤ) = -((2 : ℕ) : ℤ) from rfl, zpow_neg, zpow_natCast, inv_pow]
  obtain ⟨c, hc, hcmk⟩ := S.exists_mapCoefficients φ A
  obtain ⟨Φ, hΦ⟩ := S.exists_toStated (R := K) hu
  let G := (T.gluing.balancedAlgebra ω).val.comp
    ((AlgEquiv.opOp K (T.gluing.balancedAlgebra ω)).symm.toAlgHom.comp (AlgHom.op g))
  refine ⟨(G.comp Φ).toRingHom.comp c, fun r a => ?_, fun α h => ?_⟩
  · show G (Φ (c (r • a))) = φ r • G (Φ (c a))
    rw [hc, map_smul, map_smul]
  · show G (Φ (c (MarkedSkeinAlgebra.mk R A α h))) = _
    rw [hcmk, hΦ]
    rfl

end MarkedSurface

namespace IdealTriangulation

variable {S : MarkedSurface} {T : IdealTriangulation S} {K : Type*} [CommRing K] {ω : Kˣ}

/-- The trace of a normal diagram with positive signs and colour `c` has the sums of `c` along the
edges as greatest exponent, with a power of the parameter as coefficient. -/
theorem IsQuantumTrace.repr_edgeSum_of_plus
    {g : StatedSkeinAlgebra S.puncturedOrientation ω⁻¹ →ₐ[K] (T.gluing.balancedAlgebra ω)ᵐᵒᵖ}
    (hhom : ∀ (P : MarkedSurface), P.IsIdealTriangle → ∀ (T' : IdealTriangulation P)
      (g : StatedSkeinAlgebra P.puncturedOrientation ω⁻¹ →ₐ[K]
        (T'.gluing.ChekhovFockAlgebra ω)ᵐᵒᵖ),
      (T'.HasCornerValues ω fun α =>
        unop (g (StatedSkeinAlgebra.mk P.puncturedOrientation ω⁻¹ α))) →
      ∀ γ : StatedTangle P.punctured, ∃ c : K,
        unop (g (StatedSkeinAlgebra.mk P.puncturedOrientation ω⁻¹ γ)) =
          c • monomial ω T'.gluing.skewAdjacency (signSum (T'.endEdge γ.toTangle) γ.state))
    (hg : T.IsQuantumTrace ω g) {α : StatedTangle S.punctured} (hα : α.IsPlus)
    {c : Fin T.numFaces × Fin 3 → ℕ} (hc : T.IsNormalWithColour α.toTangle c) :
    (∃ z : ℤ, (basis ω T.gluing.skewAdjacency).repr
        ((unop (g (StatedSkeinAlgebra.mk S.puncturedOrientation ω⁻¹ α)) :
          T.gluing.balancedAlgebra ω) : T.gluing.ChekhovFockAlgebra ω)
        (T.gluing.edgeSum fun k => (c k : ℤ)) = ((ω ^ z : Kˣ) : K)) ∧
      ∀ y, (basis ω T.gluing.skewAdjacency).repr
        ((unop (g (StatedSkeinAlgebra.mk S.puncturedOrientation ω⁻¹ α)) :
          T.gluing.balancedAlgebra ω) : T.gluing.ChekhovFockAlgebra ω) y ≠ 0 →
        y ≤ T.gluing.edgeSum fun k => (c k : ℤ) := by
  classical
  obtain ⟨G, Tp, π, gp, htri, hG, hcorner, hsum⟩ := hg
  obtain ⟨G₁, Tp₁, π₁, β₁, htri₁, hG₁, hn₁⟩ := hc.exists_isNormal
  obtain ⟨β, hn⟩ := hn₁.exists_isNormal_of_isCompatible htri₁ hG₁ htri hG
  -- every piece sends the positive state to a power of the parameter times a monomial
  have hplus : ∀ k, ∃ z : ℤ,
      unop (gp k (StatedSkeinAlgebra.mk (G.piece k).puncturedOrientation ω⁻¹ ⟨β k, fun _ => 1⟩)) =
        ((ω ^ z : Kˣ) : K) • monomial ω (Tp k).gluing.skewAdjacency
          (signSum ((Tp k).endEdge (β k)) fun _ => 1) := fun k =>
    exists_value_const_eq_zpow_smul_monomial (htri k) (Tp k) ω (gp k) (hcorner k) (β k)
      (hn.isPreimage.isEmbeddedDiagram hn.isEmbeddedDiagram k) (hn.numLoops_eq k) (hn.endEdge_ne k)
      fun u hu p q hpq hlt hgap hu' => by
        have := (G.piece k).secondCountableTopology_carrier
        have : LocallyCompactSpace (G.piece k).punctured :=
          (G.piece k).punctured.isOpen.locallyCompactSpace
        obtain ⟨z, hz⟩ := StatedTangle.exists_zpow_mk_withEndHeights_swap_of_eq (R := K)
          (o := (G.piece k).puncturedOrientation) (A := ω⁻¹)
          (⟨β k, fun _ => 1⟩ : StatedTangle _)
              (hn.isPreimage.isEmbeddedDiagram hn.isEmbeddedDiagram k) hu hpq hlt hgap hu'
          rfl
        exact ⟨-z, by rw [zpow_neg, ← inv_zpow]; exact hz⟩
  choose z hz using hplus
  have hhom' := fun k (s : (β k).End → ℤˣ) => hhom _ (htri k) (Tp k) (gp k) (hcorner k) ⟨β k, s⟩
  choose d hd using hhom'
  let d' : ∀ k, ((β k).End → ℤˣ) → K := fun k =>
    Function.update (d k) (fun _ => 1) ((ω ^ z k : Kˣ) : K)
  have hd' : ∀ k s,
      unop (gp k (StatedSkeinAlgebra.mk (G.piece k).puncturedOrientation ω⁻¹ ⟨β k, s⟩)) =
        d' k s • monomial ω (Tp k).gluing.skewAdjacency (signSum ((Tp k).endEdge (β k)) s) :=
    fun k s => by
    rcases eq_or_ne s (fun _ => 1) with rfl | h
    · simpa [d'] using hz k
    · simpa [d', h] using hd k s
  have hm : ∀ k e, T.gluing.edgeSum (fun k => (c k : ℤ)) (π k e) =
      ((Finset.univ.filter fun p => (Tp k).endEdge (β k) p = e).card : ℤ) := fun k e => by
    rw [← hn.crossingCount_eq_card
      (fun k e => (Tp k).isBoundary_of_isIdealTriangle (htri k) e) hG k e]
    obtain ⟨h, hh⟩ := T.gluing.exists_side_eq (π k e)
    rw [← hh, TriangleGluing.edgeSum_side hc.isCornerData h, hc.crossingCount_side h]
    rfl
  obtain ⟨h₁, h₂⟩ := repr_eq_prod_and_le_of_sum (u := ω) π hG.2.1 (G.compatibleStates α β)
    (fun s k => unop (gp k (StatedSkeinAlgebra.mk (G.piece k).puncturedOrientation ω⁻¹ ⟨β k, s k⟩)))
    (hsum α β hn.isPreimage) (fun s k => d' k (s k))
    (fun s k => signSum ((Tp k).endEdge (β k)) (s k)) (fun s _ k => hd' k (s k)) _
    (fun s _ _ k e => (signSum_le_card _ _ _).trans (hm k e).ge) (s₀ := fun k _ => 1)
    (by
      simp only [SurfaceGluing.compatibleStates, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun _ _ _ _ _ => rfl, fun _ _ q _ => (hα q).symm⟩)
    (fun k e => by rw [hm]; exact (signSum_eq_card_iff _ _).2 (fun _ => rfl) e)
    fun s _ _ h => funext fun k =>
      funext ((signSum_eq_card_iff _ _).1 fun e => (h k e).trans (hm k e))
  refine ⟨⟨∑ k, z k, h₁.trans ?_⟩, fun y hy i => h₂ y hy i⟩
  simp only [d', Function.update_self]
  rw [← Units.coe_prod]
  congr 1
  induction (Finset.univ : Finset (Fin G.numPieces)) using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih => rw [Finset.prod_cons, Finset.sum_cons, zpow_add, ih]

end IdealTriangulation

end Canon

end
