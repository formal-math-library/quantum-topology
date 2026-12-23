import Canon.Other.Proofs.Lemmas.CharacterVariety.TraceFunction
import Canon.Other.Proofs.Lemmas.Skein.GroupSkein.CrossingRelation
import Canon.Other.Proofs.Lemmas.Skein.GroupSkein.FramingTurn
import Canon.Other.Proofs.Lemmas.Skein.GroupSkein.Knots
import Canon.Other.Proofs.Lemmas.Skein.Homotopy.HomotopyInvariance
import Canon.Other.Proofs.Lemmas.Skein.LoopClass
import Canon.Other.Proofs.Lemmas.Skein.TraceMap.AlgebraMap
import Canon.Other.Proofs.Lemmas.Skein.TraceMap.SurfaceAlgebraEquiv
import Canon.Other.Proofs.Lemmas.Skein.TwicePuncturedDiscTrace

/-!
# Points of the skein algebra at `A = -1`

Over an algebraically closed field of any characteristic every algebra map from the skein algebra
of a surface at `A = -1` to the field is the trace homomorphism of a representation in `SL(2, k)`
of the fundamental group of the surface.

Minus the value at a knot is a function of the class of the knot in the fundamental group of the
thickening, which is that of the surface. As a link is a product of knots with the classes of its
components, this function satisfies the trace identity, so it is the trace of a representation.
-/

noncomputable section

open scoped Manifold ContDiff MatrixGroups
open Module

namespace Canon.SkeinAlgebra

open Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F]
  [ChartedSpace H F] [IsManifold I ∞ F] [T2Space F] [PathConnectedSpace F]
  {S : Type*} [CommRing S] {k : Type*} [Field k] [Algebra S k] [IsAlgClosed k]

/-- Every algebra map from the skein algebra of a surface at `A = -1` over a ring to an
algebraically closed field over it is the trace homomorphism of a representation. -/
theorem exists_eq_traceHom (hE : finrank ℝ E = 2) {o : ManifoldOrientation I F} {x : F}
    (χ : SkeinAlgebra o S (-1) →ₐ[S] k) :
    ∃ ρ : FundamentalGroup F x →* SL(2, k), χ = traceHom ρ o := by
  have hE₃ : finrank ℝ (E × ℝ) = 3 := by rw [finrank_prod, hE, finrank_self]
  have hH := mk_eq_of_loopRepresents_of_free (mk_eq_of_curve_eq (thickeningOrientation o) S hE₃)
    (by simp) hE₃ (x₀ := (x, middleHeight))
  let p : FundamentalGroup (F × openUnitInterval) (x, middleHeight) →* FundamentalGroup F x :=
    FundamentalGroup.mapOfEq (thickeningProjection F) thickeningProjection_base
  have hp : Function.Bijective p := bijective_mapOfEq_thickeningProjection x
  -- classes upstairs and downstairs
  have hproj : ∀ (L : FramedLink (I.prod 𝓘(ℝ)) (F × openUnitInterval)) (i : Fin L.numComponents)
      (g : FundamentalGroup (F × openUnitInterval) (x, middleHeight)),
      LoopRepresents (L.curve i) g → LoopRepresents (fun t => (L.curve i t).1) (p g) :=
    fun L i g h =>
      TwicePuncturedDisc.loopRepresents_map (thickeningProjection F) thickeningProjection_base h
  have hlift : ∀ (L : FramedLink (I.prod 𝓘(ℝ)) (F × openUnitInterval)) (i : Fin L.numComponents)
      (g : FundamentalGroup (F × openUnitInterval) (x, middleHeight)),
      LoopRepresents (fun t => (L.curve i t).1) (p g) → LoopRepresents (L.curve i) g := by
    intro L i g h
    obtain ⟨g', hg'⟩ := exists_loopRepresents_curve L (x, middleHeight)
    obtain ⟨c, hc⟩ := isConj_iff.1 ((hproj L i _ (hg' i)).isConj h)
    obtain ⟨c', rfl⟩ := hp.2 c
    exact (hg' i).of_isConj (isConj_iff.2 ⟨c', hp.1 (by rw [map_mul, map_mul, map_inv, hc])⟩)
  -- one knot for each class
  choose K hK₁ _ hKg using fun g : FundamentalGroup (F × openUnitInterval) (x, middleHeight) =>
    exists_knot_disjoint hE₃ (FramedLink.emptyLink (I.prod 𝓘(ℝ)) (F × openUnitInterval)) g
  have hknot : ∀ (N : FramedLink (I.prod 𝓘(ℝ)) (F × openUnitInterval)), N.numComponents = 1 →
      ∀ g, (∀ i, LoopRepresents (N.curve i) g ∨ LoopRepresents (N.curve i) g⁻¹) →
        mk o S (-1) N = mk o S (-1) (K g) := by
    intro N hN g hNg
    have hsub : Subsingleton (Fin N.numComponents) := by rw [hN]; infer_instance
    have heq : ∀ N' : FramedLink (I.prod 𝓘(ℝ)) (F × openUnitInterval), N'.numComponents = 1 →
        (∀ i, LoopRepresents (N'.curve i) g) → mk o S (-1) N' = mk o S (-1) (K g) :=
      fun N' hN' h =>
        hH N' (K g) (finCongr (hN'.trans (hK₁ g).symm)) (fun _ => g) h fun i => hKg g _
    rcases hNg ⟨0, by omega⟩ with h | h
    · exact heq N hN fun i => Subsingleton.elim (⟨0, by omega⟩ : Fin N.numComponents) i ▸ h
    · obtain ⟨N', hiso, -, hN', hN'g⟩ := exists_reversed_knot N hN fun i =>
        Subsingleton.elim (⟨0, by omega⟩ : Fin N.numComponents) i ▸ h
      exact (mk_eq_of_isIsotopic o S (-1) hiso).trans (heq N' hN' hN'g)
  -- the value at a link is the product of the values at the knots of its components
  have hlink : ∀ (n : ℕ) (g : Fin n → FundamentalGroup (F × openUnitInterval) (x, middleHeight)),
      ∃ (U : FramedLink (I.prod 𝓘(ℝ)) (F × openUnitInterval))
        (e : Fin n ≃ Fin U.numComponents), (∀ i, LoopRepresents (U.curve (e i)) (g i)) ∧
          χ (mk o S (-1) U) = ∏ i, χ (mk o S (-1) (K (g i))) := by
    intro n
    induction n with
    | zero =>
      exact fun g => ⟨FramedLink.emptyLink _ _, Equiv.refl _, fun i => i.elim0,
        (map_one χ).trans (Fin.prod_univ_zero _).symm⟩
    | succ n ih =>
      intro g
      obtain ⟨U, e, hU, hprod⟩ := ih (g ∘ Fin.castSucc)
      refine ⟨U.stack (K (g (Fin.last n))), finSumFinEquiv.symm.trans
        ((Equiv.sumCongr e (finCongr (hK₁ _).symm)).trans finSumFinEquiv), fun i => ?_, ?_⟩
      · refine hlift _ _ _ ?_
        induction i using Fin.lastCases with
        | last =>
          have hlast : (finSumFinEquiv.symm (Fin.last n) : Fin n ⊕ Fin 1) = .inr 0 := by
            rw [Equiv.symm_apply_eq]; ext; simp
          simp only [Equiv.trans_apply, hlast]
          convert hproj (K (g (Fin.last n))) (finCongr (hK₁ _).symm 0) _ (hKg _ _) using 1
          funext t
          exact (congrArg (fun b : ℝ → TangentBundle (I.prod 𝓘(ℝ)) (F × openUnitInterval) =>
            (b t).proj.1) (Fin.append_right _ _ _)).trans rfl
        | cast i =>
          have hcast : (finSumFinEquiv.symm i.castSucc : Fin n ⊕ Fin 1) = .inl i := by
            rw [Equiv.symm_apply_eq]; ext; simp
          simp only [Equiv.trans_apply, hcast]
          convert hproj U (e i) _ (hU i) using 1
          · funext t
            exact (congrArg (fun b : ℝ → TangentBundle (I.prod 𝓘(ℝ)) (F × openUnitInterval) =>
              (b t).proj.1) (Fin.append_left _ _ _)).trans rfl
          · rfl
      · rw [← mk_mul_mk, map_mul, hprod, Fin.prod_univ_castSucc]
        rfl
  have hclass : ∀ (n : ℕ) (L : FramedLink (I.prod 𝓘(ℝ)) (F × openUnitInterval))
      (e : Fin n ≃ Fin L.numComponents)
      (g : Fin n → FundamentalGroup (F × openUnitInterval) (x, middleHeight)),
      (∀ i, LoopRepresents (L.curve (e i)) (g i)) →
        χ (mk o S (-1) L) = ∏ i, χ (mk o S (-1) (K (g i))) := by
    intro n L e g hg
    obtain ⟨U, e', hU, hprod⟩ := hlink n g
    exact hprod ▸ congrArg χ (hH L U (e.symm.trans e') (g ∘ e.symm)
      (fun i => by simpa using hg (e.symm i)) fun i => hU (e.symm i))
  -- minus the value at a knot is a trace function
  have h1 : -χ (mk o S (-1) (K 1)) = 2 := by
    obtain ⟨O, hO, hn, hg⟩ :=
      exists_trivialCircle (x, middleHeight) (thickeningOrientation o) hE₃
    have hc : mk o S (-1) O = -(((-1 : S) ^ 2 + (-1 : S) ^ 2)) • (1 : SkeinAlgebra o S (-1)) := by
      refine (SkeinModule.mk_trivialCircleExtension (R := S) (A := -1) hO).trans ?_
      simp
      rfl
    rw [← hknot O hn 1 fun i => .inl (hg i), hc, map_smul, map_one, Algebra.smul_def, map_neg,
        map_add, map_pow, map_neg, map_one]
    ring
  obtain ⟨ρ, hρ⟩ := CharacterVariety.exists_specialLinearGroup_trace_eq
    (f := fun g => -χ (mk o S (-1) (K g))) h1 fun g h => by
    obtain ⟨L, LA, LB, e, hg, hh, hA, hB, hAg, hBg, hrel⟩ :=
      exists_crossing_relation hE₃ (thickeningOrientation o) S g h
    have hL := hclass 2 L e ![g, h] (Fin.forall_fin_two.2 ⟨hg, hh⟩)
    rw [Fin.prod_univ_two, show mk o S (-1) L = -mk o S (-1) LA - mk o S (-1) LB from hrel,
      map_sub, map_neg, hknot LA hA _ hAg, hknot LB hB _ hBg] at hL
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hL
    linear_combination -hL
  let e := MulEquiv.ofBijective p hp
  refine ⟨ρ.comp e.symm.toMonoidHom, AlgHom.ext fun u => ?_⟩
  induction u using induction_on with
  | h0 => rw [map_zero, map_zero]
  | hadd a b ha hb => rw [map_add, map_add, ha, hb]
  | hmk c L =>
    obtain ⟨g, hg⟩ := exists_loopRepresents_curve L (x, middleHeight)
    rw [map_smul, map_smul, hclass _ L (Equiv.refl _) g hg,
      traceHom_mk (ρ.comp e.symm.toMonoidHom) o L (p ∘ g) fun i => hproj L i _ (hg i)]
    refine congrArg (c • ·) (Finset.prod_congr rfl fun i _ => ?_)
    show _ = -((ρ (e.symm (e (g i)))).1).trace
    rw [e.symm_apply_apply, hρ, neg_neg]

end Canon.SkeinAlgebra

end
