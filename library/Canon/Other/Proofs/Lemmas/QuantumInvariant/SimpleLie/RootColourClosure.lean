import Canon.Other.Proofs.Lemmas.Knot.CodeRealisation.Link
import Canon.Other.Proofs.Lemmas.Knot.Tangle.BottomTangleBraidClosure
import Canon.Other.Proofs.Lemmas.Knot.Tangle.SlicedPlanarity
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.RootCoordinates
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.RootTrace
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.TraceTable
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.Truncation.RibbonScalar
import Canon.Other.Proofs.Lemmas.QuantumInvariant.SimpleLie.ClosureTrace.ClosureValue
import Canon.Other.Proofs.Lemmas.QuantumInvariant.SimpleLie.ClosureTrace.Specialisation
import Canon.Other.Proofs.Lemmas.QuantumInvariant.SimpleLie.RootColourSlots

/-!
# Root colours on a bottom tangle have values in the Habiro ring in `q`

At every framing the coloured traces of the closure of a bottom tangle, summed over the colourings
by finitely many root weights, are the sums of the values at the universal invariant times powers
of `q`. If the twists of the weights are distinct, the framings separate the colourings: the value
of each lies in the image of the Habiro ring in `q`.

## Main results

* `Canon.CartanDatum.IsFiniteType.universalInvariant_value_mem_range_habiroSeries`
* `Canon.CartanDatum.IsFiniteType.tensorPairing_rootTrace_mem_range_habiroSeries`: the same for
  the pairing of the coefficients with the tables of the quantum traces.
-/

noncomputable section

open scoped LaurentPolynomial
open LaurentPolynomial (T C eval₂)

namespace Canon

/-- The reversed word has the inverse permutation. -/
private theorem toPerm_reverse {n : ℕ} : ∀ u : BraidWord n,
    BraidGroup.toPerm (BraidGroup.ofWord u.reverse) = (BraidGroup.toPerm (BraidGroup.ofWord u))⁻¹
  | [] => by simp
  | (i, b) :: u => by
    cases b <;> simp [BraidGroup.ofWord_append, BraidGroup.ofWord_cons, toPerm_reverse u,
      Equiv.swap_inv]

namespace BottomTangleDiagram

/-- A closure of a bottom tangle with any framings is a labelled closed braid. -/
theorem exists_representsFramed_isLabelledClosure {n : ℕ} (T : BottomTangleDiagram n) (hn : 0 < n)
    (f : Fin n → ℤ) :
    ∃ F : SpatialFramedLink, (T.framedClosure f).linkDiagram.RepresentsFramed F ∧
      ∃ (m : ℕ) (u : BraidWord (m + 1)) (l : Fin (m + 1) → Fin F.numComponents),
        BraidGroup.IsLabelledClosure (BraidGroup.ofWord u) F l := by
  obtain ⟨N, M, -, hM⟩ := LinkDiagram.IsPlanar.exists_represents
    (SlicedTangle.isPlanar_linkDiagram (T.framedClosure f))
  refine ⟨M.blackboard hM.1.immersed, ⟨M, hM, SpatialFramedLink.isIsotopic_refl _⟩, ?_⟩
  obtain ⟨v, -, -, number⟩ := T.exists_isNumberedDiagram_framedClosure
  obtain ⟨σ, -⟩ := number (f := f) (F := M.blackboard hM.1.immersed)
    ⟨M, hM, SpatialFramedLink.isIsotopic_refl _⟩
  obtain ⟨m, β, l, hl⟩ := BraidGroup.exists_isLabelledClosure_succ _ (σ ⟨0, hn⟩).pos
  obtain ⟨u, rfl⟩ := BraidGroup.ofWord_surjective β
  exact ⟨m, u, l, hl⟩

end BottomTangleDiagram

namespace CartanDatum

open LusztigSpecialisation FormalQuantumGroup

variable {I : Type} [Fintype I] [DecidableEq I] {D : CartanDatum I} {d : I → ℂˣ} {word : List I}
  [IsSymmetrisedCartan D.a d] {S : Type} [Fintype S] [DecidableEq S] {size : S → ℕ}

variable (D) in
/-- The series `exp (ℏ / 2 L)` of `s`. -/
def formalRMatrixRoot : (PowerSeries ℂ)ˣ :=
  QuantumGroup.formalExp (algebraMap ℚ ℂ (1 / (2 * D.weightDenominator)))

omit [DecidableEq I] in
variable (D) in
/-- In series in `t = √ℏ` the `L`-th power of `s` is `v`. -/
theorem parameterHom_T_one_eq_pow :
    parameterHom (T 1) = ((Units.map (HAdic.squareParameter (k := ℂ) (A := ℂ)).toRingHom.toMonoidHom
      D.formalRMatrixRoot : (PowerSeries ℂ)ˣ) : PowerSeries ℂ) ^ D.weightDenominator := by
  have hL : (D.weightDenominator : ℂ) ≠ 0 := Nat.cast_ne_zero.2 D.weightDenominator_pos.ne'
  rw [← Units.val_pow_eq_pow_val, ← map_pow, Units.coe_map, parameterHom_T, formalRMatrixRoot,
    ← zpow_natCast (QuantumGroup.formalExp _), ← QuantumGroup.formalExp_intCast_mul]
  rw [show ((D.weightDenominator : ℤ) : ℂ) * algebraMap ℚ ℂ (1 / (2 * D.weightDenominator)) =
    ((1 : ℤ) : ℂ) * algebraMap ℚ ℂ (1 / 2) by simp; field_simp]
  rfl

omit [IsSymmetrisedCartan D.a d] in
/-- The ribbon element acts on the module of highest weight `m` by the power of `s` opposite to
the twist exponent. -/
theorem _root_.Canon.FormalQuantumGroup.IsStandardData.ribbonScalar_eq_formalRMatrixRoot_zpow
    [Nonempty I] (h : IsStandardData D d word) (m : I → ℕ) :
    ribbonScalar D word ℂ (fun i => (m i : ℤ)) =
      D.formalRMatrixRoot ^ (-weylTwistExponent D m) := by
  rw [ribbonScalar, formalRMatrixRoot, ← QuantumGroup.formalExp_intCast_mul]
  congr 1
  rw [← map_intCast (algebraMap ℚ ℂ), ← map_mul]
  congr 1
  have hsum : ∀ i, ((∑ r : Fin word.length, D.wordRoot word r i : ℤ) : ℚ) = (D.twoRho i : ℚ) :=
    fun i => by rw [← h.sum_wordRoot, Finsupp.finsetSum_apply]
  have hL : (D.weightDenominator : ℚ) ≠ 0 := Nat.cast_ne_zero.2 D.weightDenominator_pos.ne'
  have hp : ((D.weightPairing (fun i => (m i : ℤ)) D.twoRho : ℤ) : ℚ) =
      ∑ i, (D.twoRho i : ℚ) * D.d i * (m i : ℤ) := by
    rw [weightPairing, Finsupp.linearCombination_apply, Finsupp.sum_fintype _ _ fun i => by simp]
    push_cast
    exact Finset.sum_congr rfl fun i _ => by simp; ring
  rw [D.eval_ribbonExponent]
  simp only [hsum, ← hp, weylTwistExponent]
  push_cast
  rw [D.weightExponent_cast]
  field_simp

/-- **Root colours on a bottom tangle.** For root weights with distinct twists and colour
functionals `Φ` as quantum traces in the lattices of their simple modules, a
value at the universal invariant in the image of the Habiro ring in `v` lies in the image of the
Habiro ring in `q`. -/
theorem IsFiniteType.universalInvariant_value_mem_range_habiroSeries (hD : D.IsFiniteType)
    (h : IsStandardData D d word)
    (Λ : ∀ j, LatticeRep D (1 : ℂ) d (size j)) {c : S → I → ℕ} {l : S → I →₀ ℤ}
    (hl : ∀ a, D.weightLattice.rootHom (l a) = fun i => (c a i : ℤ))
    (hinj : Function.Injective fun a => D.twistExponentOfRoot (l a))
    (tops : ∀ j, Fin (size j))
    (hΛ : ∀ j, IsSimpleLattice (Λ j) (fun i => (c j i : ℤ)) (tops j))
    (htop : ∀ j, (Λ j).IsHighest (tops j) fun i => (c j i : ℤ)) [Nonempty I]
    {n : ℕ} (hn : 0 < n) (T : BottomTangleDiagram n)
    {Φ : (Fin n → S) → (RootPower D.a d n →ₗ[PowerSeries ℂ] PowerSeries ℂ)}
    (hΦ : ∀ g (x : Fin n → FormalQuantumGroup D.a d),
      Φ g (List.ofFn fun i => rootLeg D.a d i (x i)).prod = HAdic.squareParameter (k := ℂ)
        (List.ofFn fun i => (Λ (g i)).toMatrixRep.balancedTrace word (x i)).prod)
    (y : Fin n → S)
    (hy : Φ y (rootUniversalInvariant D d word h T) ∈
      (HabiroRing.seriesValue (constantCoeff_parameterHom_T 1)).range) :
    Φ y (rootUniversalInvariant D d word h T) ∈ habiroSeries.range := by
  set w : (PowerSeries ℂ)ˣ := Units.map
    (HAdic.squareParameter (k := ℂ) (A := ℂ)).toRingHom.toMonoidHom D.formalRMatrixRoot
  have hwv : parameterHom (LaurentPolynomial.T 1) = (w : PowerSeries ℂ) ^ D.weightDenominator :=
    D.parameterHom_T_one_eq_pow
  refine hD.mem_range_habiroSeries_of_framed_sums hl hinj hwv
    (z := fun g => Φ g (rootUniversalInvariant D d word h T)) (fun j => ?_) y hy
  obtain ⟨F, hF, m, u, lab, hlab⟩ :=
    T.exists_representsFramed_isLabelledClosure hn fun i => (j i : ℤ)
  have hθ : ∀ a N x, truncFunctional (N := N) ((Λ a).toMatrixRep.balancedTrace word)
      (truncRibbon N h * x) =
        Ideal.Quotient.mk _ ((D.formalRMatrixRoot ^ (-weylTwistExponent D (c a)) :
            (PowerSeries ℂ)ˣ) : PowerSeries ℂ) *
          truncFunctional (N := N) ((Λ a).toMatrixRep.balancedTrace word) x := fun a N x => by
    rw [truncFunctional_balancedTrace_truncRibbon_mul h (htop a) (hΛ a)
      (fun i => Int.natCast_nonneg _) x, h.ribbonScalar_eq_formalRMatrixRoot_zpow]
  have key := sum_colourings_colouredTrace Λ h h.coe_scaling T
    (fun a => D.formalRMatrixRoot ^ (-weylTwistExponent D (c a))) hθ hF hlab hΦ fun _ => (1 : ℂ)
  simp only [Finset.prod_const_one, map_one, one_mul] at key
  have hw : ∀ a : S, ∀ i : ℕ,
      HAdic.squareParameter (k := ℂ) (((D.formalRMatrixRoot ^ (-weylTwistExponent D (c a))) ^
          (-(i : ℤ)) :
        (PowerSeries ℂ)ˣ) : PowerSeries ℂ) =
      ((w ^ weylTwistExponent D (c a) : (PowerSeries ℂ)ˣ) : PowerSeries ℂ) ^ i := fun a i => by
    rw [← zpow_mul, neg_mul_neg, zpow_mul, zpow_natCast, Units.val_pow_eq_pow_val, map_pow]
    congr 1
    simp only [w, ← map_zpow, Units.coe_map]
    rfl
  simp only [hw] at key
  rw [← key]
  refine sum_mem fun g _ => ?_
  have hcyc : ∀ p, (g ∘ lab) (BraidGroup.toPerm (BraidGroup.ofWord u.reverse) p) = (g ∘ lab) p :=
    fun p => congrArg g ((hlab.apply_eq_iff _ _).2 <| by
      rw [toPerm_reverse, ← Equiv.Perm.sameCycle_inv]
      exact Equiv.Perm.sameCycle_apply_left.2 (Equiv.Perm.SameCycle.refl _ _))
  obtain ⟨P, hP, hPinv⟩ := exists_laurent_colouredTrace Λ hΛ h u.reverse (g ∘ lab) hcyc
  rw [show algebraMap ℚ ℂ (1 / 2) * (D.weightDenominator : ℂ)⁻¹ =
    algebraMap ℚ ℂ (1 / (2 * D.weightDenominator)) by simp; ring, ← formalRMatrixRoot] at hP

  have hmap : HAdic.squareParameter (k := ℂ) (colouredTrace Λ h (g ∘ lab) u.reverse) =
      eval₂ (Int.castRingHom (PowerSeries ℂ)) w P := by
    rw [← hP]
    clear hP hPinv
    induction P using LaurentPolynomial.induction_on' with
    | add a b ha hb => simp only [map_add, ha, hb]
    | C_mul_T k a => simp [w, ← map_zpow]
  rw [hmap]
  exact hD.eval₂_mem_range_habiroSeries_of_root (fun a => ⟨l a, hl a⟩) hwv fun ζ s hs =>
      hPinv ζ s hs

/-- The pairing of the coefficients of the universal invariant with the tables of the quantum
traces of root colours with distinct twists lies in the image of the Habiro ring in `q` if it lies
in the image of the Habiro ring in `v`. -/
theorem IsFiniteType.tensorPairing_rootTrace_mem_range_habiroSeries (hD : D.IsFiniteType)
    (h : IsStandardData D d word)
    (Λ : ∀ j, LatticeRep D (1 : ℂ) d (size j)) {c : S → I → ℕ} {l : S → I →₀ ℤ}
    (hl : ∀ a, D.weightLattice.rootHom (l a) = fun i => (c a i : ℤ))
    (hinj : Function.Injective fun a => D.twistExponentOfRoot (l a))
    (tops : ∀ j, Fin (size j))
    (hΛ : ∀ j, IsSimpleLattice (Λ j) (fun i => (c j i : ℤ)) (tops j))
    (htop : ∀ j, (Λ j).IsHighest (tops j) fun i => (c j i : ℤ)) [Nonempty I]
    {n : ℕ} (hn : 0 < n) (T : BottomTangleDiagram n)
    {b : (Fin n → PBWIndex word) → PowerSeries ℂ}
    (hb : IsAdicNull (PowerSeries.X : PowerSeries ℂ) b)
    (hsum : HasAdicSum (PowerSeries.X : PowerSeries ℂ)
      (fun K => b K • coreTensorBasis D d word h K) (rootUniversalInvariant D d word h T))
    (y : Fin n → S)
    (hy : tensorPairing hb (fun i => (Λ (y i)).toMatrixRep.traceTable h) ∈
      (HabiroRing.seriesValue (constantCoeff_parameterHom_T 1)).range) :
    tensorPairing hb (fun i => (Λ (y i)).toMatrixRep.traceTable h) ∈ habiroSeries.range := by
  choose Φ hΦ using fun g : Fin n → S => exists_rootCoordinate (a := D.a) (d := d)
    (f := fun i => (Λ (g i)).toMatrixRep.balancedTrace word)
  have e := MatrixRep.legFunctional_eq_tensorPairing h hb (fun a => (Λ a).toMatrixRep) y (Φ y)
    (hΦ y) hsum
  rw [← e] at hy ⊢
  exact hD.universalInvariant_value_mem_range_habiroSeries h Λ hl hinj tops hΛ htop hn T hΦ y hy

end CartanDatum

end Canon

end
