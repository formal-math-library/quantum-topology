import Canon.Other.Proofs.Lemmas.Skein.BasedQuantumTorus.UnitLead
import Canon.Other.Proofs.Lemmas.Skein.Stated.ClassSum
import Canon.Other.Proofs.Lemmas.Skein.Stated.EndEdge
import Canon.Other.Proofs.Lemmas.Skein.QuantumTrace.LeadingTerm.ForcedState
import Canon.Other.Proofs.Lemmas.Skein.QuantumTrace.LeadingTerm.TriangleValue
import Canon.Other.Proofs.Skein.Stated.Simple

/-!
# The leading term of the trace of a diagram with raised negative components

An embedded diagram is cut into pieces in which the arcs of some of its components, the raised
ones, lie one above the other and above all other arcs. In every state that counts the negative
signs propagate along the raised arcs. If they reach all of these, the state that is negative
exactly on the raised arcs has the leading exponent, with a unit coefficient.

## Main results

* `Canon.IdealTriangulation.exists_coeff_value_eq_smul_monomial_of_split`
* `Canon.IdealTriangulation.isUnit_repr_and_le_of_splitStateSum`
-/

noncomputable section

open scoped TensorProduct Manifold

namespace Canon.IdealTriangulation

open Skein BasedQuantumTorus MulOpposite

section Piece

variable {P : MarkedSurface} {R : Type*} [CommRing R]

/-- The value on a diagram in a triangle with some arcs above the others, one above the other:
zero at a bad arc among them, and a unit multiple of the monomial of the sums of signs if there
is none and the other arcs are positive. -/
theorem exists_coeff_value_eq_smul_monomial_of_split (hP : P.IsIdealTriangle)
    (T : IdealTriangulation P) (ω : Rˣ) (g : StatedSkeinAlgebra P.puncturedOrientation ω⁻¹ →ₐ[R]
      (T.gluing.ChekhovFockAlgebra ω)ᵐᵒᵖ)
    (hg : T.HasCornerValues ω fun α =>
      unop (g (StatedSkeinAlgebra.mk P.puncturedOrientation ω⁻¹ α)))
    (hhom : ∀ γ : StatedTangle P.punctured, ∃ c : R,
      unop (g (StatedSkeinAlgebra.mk P.puncturedOrientation ω⁻¹ γ)) =
        c • monomial ω T.gluing.skewAdjacency (signSum (T.endEdge γ.toTangle) γ.state))
    (hplus : ∀ γ : Tangle P.punctured, γ.IsEmbeddedDiagram → γ.numLoops = 0 →
      (∀ i, T.endEdge γ (i, false) ≠ T.endEdge γ (i, true)) → ∃ c : R, IsUnit c ∧
        unop (g (StatedSkeinAlgebra.mk P.puncturedOrientation ω⁻¹ ⟨γ, fun _ => 1⟩)) =
          c • monomial ω T.gluing.skewAdjacency (signSum (T.endEdge γ) fun _ => 1))
    (β : Tangle P.punctured) (hloop : β.numLoops = 0) (hβ : β.IsEmbeddedDiagram)
    (hne : ∀ i, T.endEdge β (i, false) ≠ T.endEdge β (i, true))
    (raised : Fin β.numArcs → Bool) (b : Fin β.numArcs → Bool)
    (hb : ∀ i, raised i = true → ∃ f n, T.side f (n + 1) = T.endEdge β (i, b i) ∧
      T.side f n = T.endEdge β (i, !b i))
    (r : Fin β.numArcs → ℤ) (hr : Function.Injective r)
    (hsep : ∀ i j, raised j = true → (raised i = true → r i < r j) → β.IsBelow i j)
    (s : β.End → ℤˣ) :
    ∃ c : R, unop (g (StatedSkeinAlgebra.mk P.puncturedOrientation ω⁻¹ ⟨β, s⟩)) =
        c • monomial ω T.gluing.skewAdjacency (signSum (T.endEdge β) s) ∧
      (c ≠ 0 → ∀ i, raised i = true → ¬(s (i, b i) = -1 ∧ s (i, !b i) = 1)) ∧
      ((∀ i, raised i = true → ¬(s (i, b i) = -1 ∧ s (i, !b i) = 1)) →
        (∀ p, raised p.1 = false → s p = 1) → IsUnit c) := by
  classical
  let f : Fin (Fintype.card {i // raised i = true}) → Fin β.numArcs :=
    fun j => ((Fintype.equivFin {i // raised i = true}).symm j).1
  let φ : Fin (Fintype.card {i // ¬raised i = true}) → Fin β.numArcs :=
    fun j => ((Fintype.equivFin {i // ¬raised i = true}).symm j).1
  have hf : Function.Injective f := Subtype.val_injective.comp (Equiv.injective _)
  have hφ : Function.Injective φ := Subtype.val_injective.comp (Equiv.injective _)
  have hfr : ∀ j, raised (f j) = true := fun j => ((Fintype.equivFin _).symm j).2
  have hφr : ∀ j, ¬raised (φ j) = true := fun j => ((Fintype.equivFin _).symm j).2
  have hbij : Function.Bijective (Fin.append f φ) := by
    refine (Fintype.bijective_iff_injective_and_card _).2
      ⟨Fin.append_injective_iff.2 ⟨hf, hφ, fun a b h => hφr b (h ▸ hfr a)⟩, ?_⟩
    have := Fintype.card_subtype_compl fun i => raised i = true
    have h' := Fintype.card_subtype_le fun i => raised i = true
    simp only [Fintype.card_fin] at this h' ⊢
    omega
  let α : StatedTangle P.punctured := ⟨β, s⟩
  have hstack := α.isIsotopic_stack_part hloop hf hφ hbij
    fun i j => hsep _ _ (hfr i) fun h => absurd h (hφr j)
  have hinj : ∀ i, Set.InjOn (fun t => (β.arc i t).proj.1) (Set.Icc 0 1) :=
    fun i u hu t ht e => (hβ.2.2.2.2 i i u hu t ht e).2
  obtain ⟨z, hz⟩ := exists_value_eq_zpow_smul_monomial hP T ω g hg (α.part f hf) rfl
    (fun i => hinj _) (fun i => hβ.2.1 _) (fun p => T.endEdge β (f p.1, p.2))
    (fun p => T.endOnEdge_endEdge β _) (b ∘ f) (fun i => hb _ (hfr i)) (r ∘ f) (hr.comp hf)
    fun i j h => hsep _ _ (hfr j) fun _ => h
  obtain ⟨d, hd⟩ := hhom (α.part φ hφ)
  have hedge : ∀ p : Fin (Fintype.card {i // ¬raised i = true}) × Bool,
      T.endEdge (α.part φ hφ).toTangle p = T.endEdge β (φ p.1, p.2) :=
    fun p => T.endEdge_eq_iff.2 (T.endOnEdge_endEdge β (φ p.1, p.2))
  have hsum : signSum (T.endEdge β) s =
      signSum (T.endEdge (α.part φ hφ).toTangle) (α.part φ hφ).state +
        signSum (fun p => T.endEdge β (f p.1, p.2)) (α.part f hf).state := by
    funext e
    simp only [signSum, Finset.sum_filter, Pi.add_apply, Fintype.sum_prod_type, Fintype.sum_bool,
      hedge]
    rw [← (Equiv.ofBijective _ hbij).sum_comp, Fin.sum_univ_add]
    simp only [Equiv.ofBijective_apply, Fin.append_left, Fin.append_right, α]
    exact add_comm _ _
  -- the other arcs give a unit when they are positive
  have hd' : (∀ p, raised p.1 = false → s p = 1) → ∃ d' : R, IsUnit d' ∧
      unop (g (StatedSkeinAlgebra.mk P.puncturedOrientation ω⁻¹ (α.part φ hφ))) =
        d' • monomial ω T.gluing.skewAdjacency
          (signSum (T.endEdge (α.part φ hφ).toTangle) (α.part φ hφ).state) := fun h => by
    have hs : (α.part φ hφ).state = fun _ => 1 :=
      funext fun p => h (φ p.1, p.2) (Bool.not_eq_true _ ▸ hφr p.1)
    obtain ⟨d', hd', e⟩ := hplus (α.part φ hφ).toTangle
      ⟨fun i => i.elim0, fun i => hβ.2.1 _, fun i => i.elim0, fun i => i.elim0,
        fun i j u hu t ht e => (hβ.2.2.2.2 _ _ u hu t ht e).imp_left fun h => hφ h⟩ rfl
      fun i => by rw [hedge, hedge]; exact hne _
    refine ⟨d', hd', ?_⟩
    rw [show α.part φ hφ = ⟨(α.part φ hφ).toTangle, fun _ => 1⟩ by rw [← hs]]
    exact e
  let bad : Fin (Fintype.card {i // raised i = true}) → Prop := fun i =>
    s (f i, b (f i)) = -1 ∧ s (f i, !b (f i)) = 1
  have hprod : ∀ (c : R) (hc : unop (g (StatedSkeinAlgebra.mk P.puncturedOrientation ω⁻¹
        (α.part φ hφ))) = c • monomial ω T.gluing.skewAdjacency
          (signSum (T.endEdge (α.part φ hφ).toTangle) (α.part φ hφ).state)),
      ∃ w : ℤ, unop (g (StatedSkeinAlgebra.mk P.puncturedOrientation ω⁻¹ ⟨β, s⟩)) =
        (c * ((ω ^ w : Rˣ) : R) * ∏ i, if bad i then 0 else 1) •
          monomial ω T.gluing.skewAdjacency (signSum (T.endEdge β) s) := fun c hc => by
    refine ⟨z + (signSum (T.endEdge (α.part φ hφ).toTangle) (α.part φ hφ).state) ⬝ᵥ
      T.gluing.skewAdjacency.mulVec
        (signSum (fun p => T.endEdge β (f p.1, p.2)) (α.part f hf).state), ?_⟩
    rw [← StatedSkeinAlgebra.mk_eq_of_isIsotopic hstack, ← StatedSkeinAlgebra.mk_mul_mk,
      map_mul, unop_mul, hc, hz, smul_mul_smul_comm, monomial_mul_monomial, smul_smul, ← hsum]
    congr 1
    simp only [zpow_add, Units.val_mul, bad, α, Function.comp_apply]
    ring
  obtain ⟨w, hw⟩ := hprod d hd
  by_cases hall : ∀ p, raised p.1 = false → s p = 1
  · obtain ⟨d', hd'u, hd''⟩ := hd' hall
    obtain ⟨w, hw⟩ := hprod d' hd''
    refine ⟨_, hw, fun h i hi hbad => h (mul_eq_zero_of_right _ ?_), fun h _ => ?_⟩
    · exact Finset.prod_eq_zero (Finset.mem_univ ((Fintype.equivFin _) ⟨i, hi⟩))
        (if_pos (by simpa [bad, f] using hbad))
    · rw [Fintype.prod_eq_one _ fun i => if_neg (h _ (hfr i)), mul_one]
      exact hd'u.mul (Units.isUnit _)
  · refine ⟨_, hw, fun h i hi hbad => h (mul_eq_zero_of_right _ ?_), fun _ h => absurd h hall⟩
    exact Finset.prod_eq_zero (Finset.mem_univ ((Fintype.equivFin _) ⟨i, hi⟩))
      (if_pos (by simpa [bad, f] using hbad))

end Piece

variable {S : MarkedSurface} {R : Type*} [CommRing R] (T : IdealTriangulation S) (ω : Rˣ)
  (G : SurfaceGluing S) (Tp : ∀ k, IdealTriangulation (G.piece k))
  (π : ∀ k, Fin (Tp k).numEdges → Fin T.numEdges)
  (g : ∀ k, StatedSkeinAlgebra (G.piece k).puncturedOrientation ω⁻¹ →ₐ[R]
    ((Tp k).gluing.ChekhovFockAlgebra ω)ᵐᵒᵖ)

/-- The sum over compatible states of a diagram in normal position with some arcs of the pieces
raised has, as leading exponent with a unit coefficient, the numbers of ends over the edges with
the raised arcs counted negatively, if all their ends are forced to be negative and no other end
is one of theirs. -/
theorem isUnit_repr_and_le_of_splitStateSum (hπ : ∀ i, ∃ k e, π k e = i)
    (hpiece : ∀ k, (G.piece k).IsIdealTriangle)
    (hcorner : ∀ k, (Tp k).HasCornerValues ω fun α =>
      unop (g k (StatedSkeinAlgebra.mk (G.piece k).puncturedOrientation ω⁻¹ α)))
    (hhom : ∀ k (γ : StatedTangle (G.piece k).punctured), ∃ c : R,
      unop (g k (StatedSkeinAlgebra.mk (G.piece k).puncturedOrientation ω⁻¹ γ)) =
        c • monomial ω (Tp k).gluing.skewAdjacency
          (signSum ((Tp k).endEdge γ.toTangle) γ.state))
    (hplus : ∀ k (γ : Tangle (G.piece k).punctured), γ.IsEmbeddedDiagram → γ.numLoops = 0 →
      (∀ i, (Tp k).endEdge γ (i, false) ≠ (Tp k).endEdge γ (i, true)) → ∃ c : R, IsUnit c ∧
        unop (g k (StatedSkeinAlgebra.mk (G.piece k).puncturedOrientation ω⁻¹ ⟨γ, fun _ => 1⟩)) =
          c • monomial ω (Tp k).gluing.skewAdjacency (signSum ((Tp k).endEdge γ) fun _ => 1))
    {x : T.gluing.ChekhovFockAlgebra ω} {α : StatedTangle S.punctured}
    (β : ∀ k, Tangle (G.piece k).punctured)
    (hsum : gluingMapPi ω T.gluing.skewAdjacency ω (fun k => (Tp k).gluing.skewAdjacency) π x =
      ∑ s ∈ G.compatibleStates α β, PiTensorProduct.tprod R fun k =>
        unop (g k (StatedSkeinAlgebra.mk (G.piece k).puncturedOrientation ω⁻¹ ⟨β k, s k⟩)))
    (hloop : ∀ k, (β k).numLoops = 0) (hβ : ∀ k, (β k).IsEmbeddedDiagram)
    (hne : ∀ k i, (Tp k).endEdge (β k) (i, false) ≠ (Tp k).endEdge (β k) (i, true))
    (raised : ∀ k, Fin (β k).numArcs → Bool) (b : ∀ k, Fin (β k).numArcs → Bool)
    (hb : ∀ k i, raised k i = true → ∃ f n, (Tp k).side f (n + 1) = (Tp k).endEdge (β k) (i, b k i)
      ∧ (Tp k).side f n = (Tp k).endEdge (β k) (i, !b k i))
    (r : ∀ k, Fin (β k).numArcs → ℤ) (hr : ∀ k, Function.Injective (r k))
    (hsep : ∀ k i j, raised k j = true → (raised k i = true → r k i < r k j) →
      (β k).IsBelow i j)
    (hglue : ∀ k p k' p', G.thickProj k ((β k).endPoint p).proj =
      G.thickProj k' ((β k').endPoint p').proj → raised k p.1 = raised k' p'.1)
    (hsign : ∀ k p q, G.thickProj k ((β k).endPoint p).proj = (α.endPoint q).proj →
      α.state q = if raised k p.1 then -1 else 1)
    (hforced : ∀ k p, raised k p.1 = true → G.IsForcedMinus α β b k p)
    (m : Fin T.numEdges → ℤ)
    (hm : ∀ k e, m (π k e) =
      signSum ((Tp k).endEdge (β k)) (fun p => if raised k p.1 then -1 else 1) e) :
    HasUnitLead x m := by
  classical
  choose c hc hzero hunit using fun k => exists_coeff_value_eq_smul_monomial_of_split (hpiece k)
    (Tp k) ω (g k) (hcorner k) (hhom k) (hplus k) (β k) (hloop k) (hβ k) (hne k) (raised k)
    (b k) (hb k) (r k) (hr k) (hsep k)
  let s₀ : ∀ k, (β k).End → ℤˣ := fun k p => if raised k p.1 then -1 else 1
  have hs₀ : G.IsCompatibleState α β s₀ := ⟨fun k p k' p' e => by simp [s₀, hglue k p k' p' e],
    fun k p q e => (hsign k p q e).symm⟩
  -- forced ends are raised and negative in every state that counts
  have hneg : ∀ s ∈ G.compatibleStates α β, (∀ k, c k (s k) ≠ 0) →
      ∀ k p, s₀ k p = -1 → s k p = -1 := fun s hs hne' k p hp => by
    have hcs := (Finset.mem_filter.1 hs).2
    have hp' : raised k p.1 = true := by
      by_contra h
      simp [s₀, h] at hp
    suffices ∀ {k p}, G.IsForcedMinus α β b k p → raised k p.1 = true ∧ s k p = -1 from
      (this (hforced k p hp')).2
    intro k p h
    induction h with
    | boundary he hq =>
      refine ⟨?_, (hcs.2 _ _ _ he).trans hq⟩
      have := hsign _ _ _ he
      by_contra h
      simp [h, hq] at this
    | glue _ he ih => exact ⟨(hglue _ _ _ _ he).symm.trans ih.1, (hcs.1 _ _ _ _ he).symm.trans ih.2⟩
    | across _ ih =>
      exact ⟨ih.1, (Int.units_eq_one_or _).resolve_left fun h1 =>
        hzero _ _ (hne' _) _ ih.1 ⟨ih.2, h1⟩⟩
  obtain ⟨h, h'⟩ := repr_eq_prod_and_le_of_sum (u := ω) π hπ (G.compatibleStates α β) _ hsum
    (fun s k => c k (s k)) (fun s k => signSum ((Tp k).endEdge (β k)) (s k))
    (fun s _ k => hc k (s k)) m
    (fun s hs hne' k e => (signSum_le_signSum _ (hneg s hs hne' k) e).trans (hm k e).ge)
    (s₀ := s₀) (Finset.mem_filter.2 ⟨Finset.mem_univ _, hs₀⟩) (fun k e => (hm k e).symm)
    fun s hs hne' he => funext fun k =>
      eq_of_signSum_eq _ (hneg s hs hne' k) fun e => (he k e).trans (hm k e)
  refine ⟨h ▸ IsUnit.prod_iff.2 fun k _ => hunit k _ (fun i hi hbad => ?_) fun p hp => ?_,
    fun a ha => h' a ha⟩
  · simp [s₀, hi] at hbad
  · simp [s₀, hp]

end Canon.IdealTriangulation
