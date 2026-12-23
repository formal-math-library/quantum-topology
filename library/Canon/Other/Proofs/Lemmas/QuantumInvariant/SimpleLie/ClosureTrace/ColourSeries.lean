import Canon.Other.Proofs.Lemmas.Knot.Tangle.EmptyBottomTangle
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.IntegralCore.Parity
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.TraceTable
import Canon.Other.Proofs.Lemmas.QuantumInvariant.BottomTangle.Values
import Canon.Other.Proofs.Lemmas.QuantumInvariant.ColouredSplitCurl
import Canon.Other.Proofs.Lemmas.QuantumInvariant.SimpleLie.RootColourClosure

/-!
# The series of the coloured invariants of the closure of a bottom tangle

The coloured invariants of the closure of a bottom tangle are the values of Laurent polynomials
in `s`, `s ^ L = v`. For colours in a finite set, whatever natural coefficients they get, the
combination of the series of these polynomials over the colourings of the components is that of
the pairings of the universal invariant with the trace tables over the colourings of the slots,
times the powers of `s` that the framings give.

## Main results

* `Canon.BottomTangleDiagram.exists_colourSeries`
-/

noncomputable section

open scoped LaurentPolynomial
open LaurentPolynomial (eval₂)

namespace Canon

namespace CartanDatum

variable {I : Type} [Fintype I] (D : CartanDatum I)

/-- The series of `s` has constant term one. -/
theorem constantCoeff_squareParameter_formalRMatrixRoot :
    PowerSeries.constantCoeff
      (HAdic.squareParameter (k := ℂ) (D.formalRMatrixRoot : PowerSeries ℂ)) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, show (0 : ℕ) = 2 * 0 from rfl,
    HAdic.coeff_squareParameter, PowerSeries.coeff_zero_eq_constantCoeff_apply]
  exact QuantumGroup.constantCoeff_formalExp _

end CartanDatum

namespace BottomTangleDiagram

open CartanDatum FormalQuantumGroup LusztigSpecialisation

variable {I : Type} [Fintype I] [DecidableEq I] {D : CartanDatum I} {d : I → ℂˣ} {w : List I}
  {n : ℕ} {size : (I → ℕ) → ℕ}

/-- A sum over the colourings from a finite set is one over the colourings by its elements. -/
private theorem sum_piFinset_eq_sum {α M : Type*} [AddCommMonoid M] {m : ℕ} (S : Finset α)
    (F : (Fin m → α) → M) :
    ∑ g ∈ Fintype.piFinset fun _ : Fin m => S, F g = ∑ g : Fin m → S, F fun i => g i :=
  Finset.sum_bij' (fun g hg i => ⟨g i, Fintype.mem_piFinset.1 hg i⟩) (fun g _ i => (g i : α))
    (fun _ _ => Finset.mem_univ _) (fun g _ => Fintype.mem_piFinset.2 fun i => (g i).2)
    (fun _ _ => rfl) (fun _ _ => rfl) fun _ _ => rfl

/-- Without slots the pairing of the universal invariant is one. -/
private theorem tensorPairing_universalInvariant_zero (h : IsStandardData D d w)
    (T : BottomTangleDiagram 0) {c : (Fin 0 → PBWIndex w) → PowerSeries ℂ}
    (hc : IsAdicNull (PowerSeries.X : PowerSeries ℂ) c)
    (hx : HasAdicSum (PowerSeries.X : PowerSeries ℂ)
      (fun J ↦ c J • coreTensorBasis D d w h J) (rootUniversalInvariant D d w h T))
    (tab : Fin 0 → PBWIndex w → PowerSeries ℂ) : tensorPairing hc tab = 1 := by
  have := h.isSymmetrisedCartan
  obtain ⟨Φ, hΦ⟩ := exists_rootCoordinate (a := D.a) (d := d)
    (f := fun i : Fin 0 => i.elim0)
  have e : Φ (rootUniversalInvariant D d w h T) = tensorPairing hc tab := by
    refine eq_tensorPairing hc ?_
    convert hx.map Φ using 2 with J
    simp only [coreTensorBasis, List.ofFn_zero, List.prod_nil, map_one] at hΦ ⊢
    simp [hΦ fun _ => 1]
  rw [← e]
  refine PowerSeries.ext fun p => sub_eq_zero.1 ?_
  set N := p + 1
  obtain ⟨z, hz, hzv⟩ := exists_value_universalInvariant_truncation h
    (isRibbonElement_truncRibbon (N := N) h) (balancedElement_truncRibbon h) T
    (fun i : Fin 0 => i.elim0) hΦ
  rw [universalInvariant_of_slices_nil _ T T.slices_eq_nil, PiTensorProduct.lift.tprod,
    MultilinearMap.compLinearMap_apply, MultilinearMap.mkPiAlgebra_apply, Finset.univ_eq_empty,
    Finset.prod_empty, ← map_one (Ideal.Quotient.mk _), Ideal.Quotient.eq,
    Ideal.mem_span_singleton] at hzv
  obtain ⟨r, hr⟩ := hzv
  have h₁ : (PowerSeries.X : PowerSeries ℂ) ^ (2 * N) ∣
      HAdic.squareParameter (k := ℂ) z - 1 := by
    refine ⟨HAdic.squareParameter (k := ℂ) r, ?_⟩
    rw [← map_one (HAdic.squareParameter (k := ℂ) (A := ℂ)), ← map_sub, hr, map_mul,
      HAdic.squareParameter_X_pow]
  rw [← map_sub]
  refine PowerSeries.X_pow_dvd_iff.1 ?_ p (show p < 2 * N by omega)
  simpa using dvd_add hz h₁

/-- **The series of the coloured invariants of the closure.** A braid with the closure as its
labelled closure has coloured invariants that are values of Laurent polynomials in `s`, and the
combinations of their series over the colourings from `S` are those of the pairings with the
trace tables times the powers of `s` of the framings `e`. -/
theorem exists_colourSeries [Nonempty I] (h : IsStandardData D d w) (T : BottomTangleDiagram n)
    (e : Fin n → ℤ) {F : SpatialFramedLink}
    (hF : (T.framedClosure e).linkDiagram.RepresentsFramed F)
    (Λ : ∀ l : I → ℕ, LatticeRep D (1 : ℂ) d (size l)) {tops : ∀ l, Fin (size l)}
    (hΛ : ∀ l : I → ℕ, IsSimpleLattice (Λ l) (fun i => (l i : ℤ)) (tops l))
    (htop : ∀ l : I → ℕ, (Λ l).IsHighest (tops l) fun i => (l i : ℤ))
    {c : (Fin n → PBWIndex w) → PowerSeries ℂ}
    (hc : IsAdicNull (PowerSeries.X : PowerSeries ℂ) c)
    (hx : HasAdicSum (PowerSeries.X : PowerSeries ℂ)
      (fun J ↦ c J • coreTensorBasis D d w h J) (rootUniversalInvariant D d w h T))
    (S : Finset (I → ℕ)) :
    ∃ (s : (PowerSeries ℂ)ˣ) (m : ℕ) (β : BraidGroup m) (f : Fin m → Fin F.numComponents)
      (P : (Fin F.numComponents → I → ℕ) → ℤ[T;T⁻¹]),
      PowerSeries.constantCoeff (s : PowerSeries ℂ) = 1 ∧ (s : PowerSeries ℂ) ≠ 1 ∧
      parameterHom (LaurentPolynomial.T 1) = (s : PowerSeries ℂ) ^ D.weightDenominator ∧
      β.IsLabelledClosure F f ∧
      (∀ g ∈ Fintype.piFinset fun _ : Fin F.numComponents => S, ∀ ζ r : ℂˣ,
        r ^ D.weightDenominator = ζ →
          IsColouredInvariant D ζ r (fun j => WeylModule D ζ (g j)) β f
            (eval₂ (Int.castRingHom ℂ) r (P g))) ∧
      ∀ k : (I → ℕ) → ℕ,
        ∑ g ∈ Fintype.piFinset fun _ : Fin F.numComponents => S,
            (∏ j, (k (g j) : PowerSeries ℂ)) * eval₂ (Int.castRingHom _) s (P g) =
          ∑ g ∈ Fintype.piFinset fun _ : Fin n => S,
            (∏ i, (k (g i) : PowerSeries ℂ)) *
              ((∏ i, ((s ^ (e i * weylTwistExponent D (g i)) : (PowerSeries ℂ)ˣ) :
                  PowerSeries ℂ)) *
                tensorPairing hc fun i => (Λ (g i)).toMatrixRep.traceTable h) := by
  classical
  have := h.isSymmetrisedCartan
  set sq : PowerSeries ℂ →ₐ[ℂ] PowerSeries ℂ := HAdic.squareParameter (k := ℂ)
  set s : (PowerSeries ℂ)ˣ := Units.map sq.toRingHom.toMonoidHom D.formalRMatrixRoot with hs
  have hsv : parameterHom (LaurentPolynomial.T 1) =
      (s : PowerSeries ℂ) ^ D.weightDenominator := D.parameterHom_T_one_eq_pow
  have hs1 : (s : PowerSeries ℂ) ≠ 1 := fun h1 =>
    parameterHom_T_ne_one one_ne_zero (by rw [hsv, h1, one_pow])
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · -- no components
    obtain ⟨v, -, -, number⟩ := T.exists_isNumberedDiagram_framedClosure
    obtain ⟨σ, -⟩ := number hF
    obtain ⟨m, β, f, hl⟩ := BraidGroup.exists_isLabelledClosure F
    rcases m with _ | m
    swap
    · exact (σ.symm (f 0)).elim0
    obtain ⟨u, rfl⟩ := BraidGroup.ofWord_surjective β
    obtain rfl : u = [] := List.eq_nil_iff_forall_not_mem.2 fun a _ => a.1.elim0
    refine ⟨s, 0, _, f, fun _ => 1, D.constantCoeff_squareParameter_formalRMatrixRoot, hs1, hsv, hl,
      fun g _ ζ r hr => ?_, fun k => ?_⟩
    · obtain ⟨x, hx'⟩ := exists_isColouredInvariant_weylModule (k := ℂ) g h.isFiniteType hr
        (BraidGroup.ofWord []) f fun p => p.elim0
      have e := (BraidGroup.ofWord_nil (n := 0) ▸ hx').eq_prod_one
      rw [Finset.univ_eq_empty, Finset.prod_empty] at e
      simpa [← e] using hx'
    · have : IsEmpty (Fin F.numComponents) := σ.symm.isEmpty
      simp only [sum_piFinset_eq_sum, Fintype.sum_unique, Finset.univ_eq_empty, Finset.prod_empty,
        map_one, tensorPairing_universalInvariant_zero h T hc hx, mul_one]
  obtain ⟨v, -, -, number⟩ := T.exists_isNumberedDiagram_framedClosure
  obtain ⟨σ, -⟩ := number hF
  obtain ⟨m, β, f, hl⟩ := BraidGroup.exists_isLabelledClosure_succ F (σ ⟨0, hn⟩).pos
  obtain ⟨u, rfl⟩ := BraidGroup.ofWord_surjective β
  set Λ' : ∀ j : S, LatticeRep D (1 : ℂ) d (size j) := fun j => Λ j
  have hΛ' : ∀ j : S, IsSimpleLattice (Λ' j) (fun i => (j.1 i : ℤ)) (tops j) := fun j => hΛ j
  have hcyc : ∀ p, f (BraidGroup.toPerm (BraidGroup.ofWord u) p) = f p := fun p =>
    (hl.apply_eq_iff _ p).2 (Equiv.Perm.SameCycle.refl _ _).apply_left
  choose P hPs hPinv using fun g : Fin F.numComponents → S =>
    exists_laurent_colouredTrace Λ' hΛ' h u (g ∘ f) fun p => congrArg g (hcyc p)
  refine ⟨s, m + 1, _, f, fun g => if hg : ∀ j, g j ∈ S then P fun j => ⟨g j, hg j⟩ else 0,
    D.constantCoeff_squareParameter_formalRMatrixRoot, hs1, hsv, hl, fun g hg ζ r hr => ?_,
    fun k => ?_⟩
  · rw [Fintype.mem_piFinset] at hg
    simp only [dif_pos hg]
    set g' : Fin F.numComponents → S := fun j => ⟨g j, hg j⟩
    obtain ⟨x, hx'⟩ := exists_isColouredInvariant_weylModule (k := ℂ) g h.isFiniteType hr _ f hcyc
    exact (IsColouredInvariant.eq_of_rename (g := fun j : S => j.1) h.isFiniteType g' hx'
      (hPinv g' ζ r hr)) ▸ hx'
  -- the twists of the colours
  set θ : S → (PowerSeries ℂ)ˣ := fun j => D.formalRMatrixRoot ^ (-weylTwistExponent D j.1)
  have hθ : ∀ j N x, truncFunctional (N := N) ((Λ' j).toMatrixRep.balancedTrace w)
      (truncRibbon N h * x) = Ideal.Quotient.mk _ (θ j : PowerSeries ℂ) *
        truncFunctional (N := N) ((Λ' j).toMatrixRep.balancedTrace w) x := fun j N x => by
    rw [truncFunctional_balancedTrace_truncRibbon_mul h (htop j) (hΛ' j)
      (fun i => Int.natCast_nonneg _) x, h.ribbonScalar_eq_formalRMatrixRoot_zpow]
  have hw : ∀ (j : S) (i : Fin n), sq ((θ j ^ (-e i) : (PowerSeries ℂ)ˣ) : PowerSeries ℂ) =
      ((s ^ (e i * weylTwistExponent D j.1) : (PowerSeries ℂ)ˣ) : PowerSeries ℂ) := fun j i => by
    rw [← zpow_mul, neg_mul_neg, mul_comm, hs, ← map_zpow, Units.coe_map]
    rfl
  choose Φ hΦ using fun g : Fin n → S => exists_rootCoordinate (a := D.a) (d := d)
    (f := fun i => (Λ' (g i)).toMatrixRep.balancedTrace w)
  have hroot : algebraMap ℚ ℂ (1 / 2) * (D.weightDenominator : ℂ)⁻¹ =
      algebraMap ℚ ℂ (1 / (2 * D.weightDenominator)) := by simp; ring
  have hmap : ∀ g : Fin F.numComponents → S,
      sq (colouredTrace Λ' h (g ∘ f) u) = eval₂ (Int.castRingHom _) s (P g) := fun g => by
    rw [← hPs g, hroot, ← formalRMatrixRoot]
    generalize P g = Q
    induction Q using LaurentPolynomial.induction_on' with
    | add a b ha hb => simp only [map_add, ha, hb]
    | C_mul_T a b => simp [hs, ← map_zpow]
  have key := sum_colourings_colouredTrace Λ' h h.coe_scaling T θ hθ hF hl hΦ
    fun j => (k j : ℂ)
  simp only [sq] at hmap hw
  simp only [map_prod, map_natCast, colouredTrace_reverse Λ' h hΛ'
    (fun j i => Int.natCast_nonneg _), hmap, hw] at key
  rw [sum_piFinset_eq_sum, sum_piFinset_eq_sum]
  simp only [MatrixRep.legFunctional_eq_tensorPairing h hc (fun j => (Λ' j).toMatrixRep) _ _
    (hΦ _) hx] at key
  refine Eq.trans (Finset.sum_congr rfl fun g _ => ?_) (key.trans ?_)
  · simp only [dif_pos fun j => (g j).2, Subtype.coe_eta]
  · exact Finset.sum_congr rfl fun g _ => mul_assoc _ _ _

end BottomTangleDiagram

end Canon

end
