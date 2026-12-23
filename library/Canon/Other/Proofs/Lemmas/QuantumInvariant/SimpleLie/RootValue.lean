import Canon.Other.Proofs.Lemmas.QuantumInvariant.SimpleLie.CentralSlot
import Canon.Other.Proofs.Lemmas.QuantumInvariant.SimpleLie.ColourSum
import Canon.Other.Proofs.Lemmas.QuantumInvariant.SimpleLie.InductionValue

/-!
# The value at a root of the twist value of a bottom tangle

Tables `t ε` of the twist forms and `tr m` of the quantum traces on the rescaled monomials turn
the coefficients `c` of a tensor into series, by pairing. If every partial evaluation with colours
before a slot and twist forms from it on is a central element of the completed core, if twist form
and traces of central elements are read off their Cartan parts and if the pairings with colours
are the coloured invariants of the closure, then the pairing with twist forms, as an element of
the Habiro ring, takes at a root of `Z'_g` the value of the invariant of the surgery.

## Main results

* `Canon.BottomTangleDiagram.IsFramedPresentation.isLieWRTInvariant_eval`
-/

noncomputable section

open scoped LaurentPolynomial
open LaurentPolynomial (eval₂)

namespace Canon.BottomTangleDiagram

open CartanDatum FormalQuantumGroup HabiroRing LusztigSpecialisation Function

variable {I : Type} [Fintype I] [DecidableEq I] {D : CartanDatum I} {ζ : ℂˣ} {d : I → ℂˣ}
  {w : List I} {n m : ℕ} {T : BottomTangleDiagram n} {ε : Fin n → ℤˣ} {L F : SpatialFramedLink}

/-- The table in slot `i`: the twist form of the sign of the slot, or a colour. -/
def slotTable (t : ℤˣ → PBWIndex w → PowerSeries ℂ)
    (tr : (I → ℕ) → PBWIndex w → PowerSeries ℂ) (ε : Fin n → ℤˣ) (i : Fin n) :
    Option (I → ℕ) → PBWIndex w → PowerSeries ℂ :=
  fun a ↦ a.elim (t (ε i)) tr

/-- **The specialisation of the twist value is the invariant.** -/
theorem IsFramedPresentation.isLieWRTInvariant_eval [Fintype D.weightLattice.weylGroup]
    (hT : T.IsFramedPresentation (fun i ↦ (ε i : ℤ)) L) {M : ClosedOrientedManifold 3}
    (hM : M.IsPresentedBy L) (hζ : D.IsWRTRoot ζ) (h : IsStandardData D d w) {u : ℤˣ → ℂ}
    (hu : ∀ e : ℤˣ, u e ≠ 0 ∧ D.IsColourValue ζ (BraidGroup.σ (n := 2) 0 ^ (e : ℤ))
      (fun _ ↦ ()) (fun _ : Unit ↦ D.kirbyCandidate ζ) (u e))
    (t : ℤˣ → PBWIndex w → PowerSeries ℂ) (tr : (I → ℕ) → PBWIndex w → PowerSeries ℂ)
    (htwist : ∀ (e : ℤˣ) (c₁ : (Fin 1 → PBWIndex w) → PowerSeries ℂ) (y : RootPower D.a d 1),
      IsAdicNull (PowerSeries.X : PowerSeries ℂ) c₁ →
      HasAdicSum (PowerSeries.X : PowerSeries ℂ) (fun J ↦ c₁ J • coreTensorBasis D d w h J) y →
      (∀ x, Commute y x) → ∀ z, HasAdicSum (PowerSeries.X : PowerSeries ℂ)
        (fun K ↦ c₁ (fun _ ↦ K) * t e K) z →
      (Fintype.card D.weightLattice.weylGroup : PowerSeries ℂ) *
          D.twistDenominator (rootParameter ℂ) e * z =
        D.gaussSeries e (D.cartanSeries ℂ D.denominatorSquare *
          cartanPart fun J ↦ c₁ fun _ ↦ J))
    (htrace : ∀ (l : I → ℕ) (c₁ : (Fin 1 → PBWIndex w) → PowerSeries ℂ) (y : RootPower D.a d 1),
      IsAdicNull (PowerSeries.X : PowerSeries ℂ) c₁ →
      HasAdicSum (PowerSeries.X : PowerSeries ℂ) (fun J ↦ c₁ J • coreTensorBasis D d w h J) y →
      (∀ x, Commute y x) → ∀ z, HasAdicSum (PowerSeries.X : PowerSeries ℂ)
        (fun K ↦ c₁ (fun _ ↦ K) * tr l K) z →
      z = cartanEval (fun j ↦ ((D.d j * (l j : ℤ) : ℤ) : ℂ)) (cartanPart fun J ↦ c₁ fun _ ↦ J) *
        parameterHom (D.dimensionLaurent l))
    {c : (Fin n → PBWIndex w) → PowerSeries ℂ}
    (hc : IsAdicNull (PowerSeries.X : PowerSeries ℂ) c) {U : AddSubgroup (RootPower D.a d 1)}
    (hU : ∀ a : PBWIndex w →₀ ℤ[T;T⁻¹],
      (a.sum fun J r ↦ parameterHom r • rootLeg D.a d (0 : Fin 1) (evenMonomial D d w J)) ∈ U →
        ∀ κ, pbwScale D ((0, κ, 0) : PBWIndex w) ∣ a (0, κ, 0))
    (hrange : ∀ a : Fin n → Option (I → ℕ),
      (∀ j, a j = none ∨ ∃ l ∈ (D.kirbyCandidate ζ).support, a j = some l) →
      slotPairing hc (slotTable t tr ε) a ∈
        (seriesValue (constantCoeff_parameterHom_T 1)).range)
    (hslot : ∀ (i : Fin n) (a : Fin n → Option (I → ℕ)),
      (∀ j < i, ∃ l ∈ (D.kirbyCandidate ζ).support, a j = some l) → (∀ j, i ≤ j → a j = none) →
      ∃ (y : RootPower D.a d 1) (wt : PBWIndex w → I →₀ ℤ),
        HasAdicSum (PowerSeries.X : PowerSeries ℂ)
          (fun K ↦ partialPairing hc (fun j ↦ slotTable t tr ε j (a j)) i K •
            coreTensorBasis D d w h fun _ : Fin 1 ↦ K) y ∧
        (∀ x, Commute y x) ∧
        y ∈ mixedCompletion (braidedCore (evenMonomial D d w) wt (pbwScaleRoot D) 1) U)
    (hF : (T.framedClosure fun i ↦ (ε i : ℤ)).linkDiagram.RepresentsFramed F)
    {β : BraidGroup m} {f : Fin m → Fin F.numComponents} (hl : β.IsLabelledClosure F f)
    {s : (PowerSeries ℂ)ˣ} (hs : PowerSeries.constantCoeff (s : PowerSeries ℂ) = 1)
    (hs1 : (s : PowerSeries ℂ) ≠ 1)
    (hsv : parameterHom (LaurentPolynomial.T 1) = (s : PowerSeries ℂ) ^ D.weightDenominator)
    (P : (Fin F.numComponents → I → ℕ) → ℤ[T;T⁻¹])
    (hP : ∀ g ∈ Fintype.piFinset fun _ : Fin F.numComponents => (D.kirbyCandidate ζ).support,
      IsColouredInvariant D (D.quantumParameter ζ) (D.rMatrixRoot ζ)
        (fun j => WeylModule D (D.quantumParameter ζ) (g j)) β f
        (eval₂ (Int.castRingHom ℂ) (D.rMatrixRoot ζ) (P g)))
    (hsum : ∀ k : (I → ℕ) → ℕ,
      ∑ g ∈ Fintype.piFinset fun _ : Fin F.numComponents => (D.kirbyCandidate ζ).support,
          (∏ j, (k (g j) : PowerSeries ℂ)) * eval₂ (Int.castRingHom _) s (P g) =
        ∑ g ∈ Fintype.piFinset fun _ : Fin n => (D.kirbyCandidate ζ).support,
          (∏ i, (k (g i) : PowerSeries ℂ)) *
            ((∏ i, ((s ^ ((ε i : ℤ) * weylTwistExponent D (g i)) : (PowerSeries ℂ)ˣ) :
                PowerSeries ℂ)) * slotPairing hc (slotTable t tr ε) (some ∘ g)))
    (hroot : IsOfFinOrder (D.rMatrixRoot ζ : ℂ)) (hq : IsOfFinOrder (D.quantumParameter ζ : ℂ))
    {J : HabiroRing ℤ} (hJ : seriesValue (constantCoeff_parameterHom_T 1) J =
      slotPairing hc (slotTable t tr ε) fun _ ↦ none) :
    M.IsLieWRTInvariant D ζ (eval (D.quantumParameter ζ : ℂ) hq J) := by
  classical
  refine hT.isLieWRTInvariant_of_slotStep hM hζ hu hF hc (slotTable t tr ε) _
    (seriesValue_injective _ (parameterHom_T_ne_one one_ne_zero)) _
    (fun e l ↦ ((D.rMatrixRoot ζ ^ ((e : ℤ) * weylTwistExponent D l) : ℂˣ) : ℂ)) hrange
    (fun i a hlt hge J G hJa hGa ↦ ?_) (fun G hG ↦ ?_) hJ
  · obtain ⟨y, wt, hy, hcen, hmem⟩ := hslot i a hlt hge
    set tab := fun j ↦ slotTable t tr ε j (a j) with htab
    set σ : (Fin 1 → PBWIndex w) ≃ PBWIndex w := Equiv.funUnique (Fin 1) (PBWIndex w)
    have hnull : IsAdicNull (PowerSeries.X : PowerSeries ℂ)
        (partialPairing hc tab i ∘ σ) := fun N ↦
      (isAdicNull_partialPairing hc tab i N).preimage σ.injective.injOn
    have hsum : HasAdicSum (PowerSeries.X : PowerSeries ℂ)
        (fun J ↦ (partialPairing hc tab i ∘ σ) J • coreTensorBasis D d w h J) y := by
      convert hy.comp_equiv σ using 2 with J
      rw [comp_apply, comp_apply, show (fun _ : Fin 1 ↦ σ J) = J from
        funext fun j ↦ congrArg J (Subsingleton.elim _ j)]
    have hval : ∀ (b : Option (I → ℕ)) (x : PowerSeries ℂ),
        x = slotPairing hc (slotTable t tr ε) (update a i b) →
        HasAdicSum (PowerSeries.X : PowerSeries ℂ)
          (fun K ↦ (partialPairing hc tab i ∘ σ) (fun _ ↦ K) * slotTable t tr ε i b K) x :=
      fun b x hx ↦ by
      have e : (fun j ↦ slotTable t tr ε j (update a i b j)) =
          update tab i (slotTable t tr ε i b) := funext fun j ↦ by
        rcases eq_or_ne j i with rfl | hj <;> simp [tab, *]
      rw [hx, slotPairing, e]
      exact hasAdicSum_tensorPairing_update hc tab i _
    refine hζ.2.1.eval_twistValue_of_mem_mixedCompletion (ε i) (hu (ε i)).2 h hnull hsum hcen
      hU hmem (htwist _ _ y hnull hsum hcen _ (hval none _ ?_)) hJa G (fun l hl' ↦ ?_) hq
    · rw [update_eq_self_iff.2 (hge i le_rfl).symm]
    · exact htrace l _ y hnull hsum hcen _ (hval (some l) _ (hGa l hl'))
  · refine h.isFiniteType.isLinkColourValue_sum_of_series hroot hl _ ε hs hs1 hsv G P hP
      (fun k ↦ (hsum k).trans (Finset.sum_congr rfl fun g hg ↦ ?_)) hq
    rw [hG g hg]

end Canon.BottomTangleDiagram

end
