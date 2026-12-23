import Canon.RepresentationTheory.Endoscopy.KGroup.Transfer
import Canon.RepresentationTheory.Endoscopy.KGroup.Sanity
import Canon.NT.Witnesses.AlgebraicGeometry.Group.Reductive.Parabolic

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry AffineGroupScheme
open scoped TensorProduct

namespace AlgebraicGroup.KGroup.TransferSanity

local notation "Ω₃" => AlgebraicClosure (ZMod 3)

/-- `2 = -1 ∈ 𝔽_3ˣ`. -/
def m₁ : (ZMod 3)ˣ := Units.mk0 2 (by decide)

section RatPlaces

open NT.Witnesses.AlgebraicGeometry.Shimura.Datum.Adelic

/-- `p` is prime for `p : Nat.Primes`. -/
theorem factPrimes (p : Nat.Primes) : Fact p.1.Prime := ⟨p.2⟩

attribute [local instance] factPrimes

/-- `\bar ℚ / ℚ` is algebraic, for the `ℚ`-algebra structure instance search finds (the
`ℚ`-algebra structures agree). -/
theorem isAlgebraic_algebraicClosure_rat : Algebra.IsAlgebraic ℚ (AlgebraicClosure ℚ) := by
  convert AlgebraicClosure.isAlgebraic (k := ℚ)
  · rfl
  · exact Subsingleton.elim _ _

attribute [local instance] isAlgebraic_algebraicClosure_rat

/-- The places of `ℚ`: `none = ∞`, `some p` the `p`-adic place. -/
abbrev RatPlace : Type := Option Nat.Primes

/-- The completion `ℚ_v`: `ℚ_∞ = ℝ`, `ℚ_p`. -/
abbrev ratCompletion : RatPlace → Type
  | none => ℝ
  | some p => ℚ_[p.1]

/-- An algebraic closure of `ℚ_v`: `ℂ`, `\bar ℚ_p`. -/
abbrev ratCompletionClosure : RatPlace → Type
  | none => ℂ
  | some p => AlgebraicClosure ℚ_[p.1]

/-- `ℚ_v` is a field. -/
instance instFieldRatCompletion : ∀ v, Field (ratCompletion v)
  | none => inferInstanceAs (Field ℝ)
  | some p => inferInstanceAs (Field ℚ_[p.1])

/-- `ℚ_v` is perfect (characteristic `0`). -/
instance instPerfectFieldRatCompletion : ∀ v, PerfectField (ratCompletion v)
  | none => inferInstanceAs (PerfectField ℝ)
  | some p => inferInstanceAs (PerfectField ℚ_[p.1])

/-- The topology of `ℚ_v`. -/
instance instTopologicalSpaceRatCompletion : ∀ v, TopologicalSpace (ratCompletion v)
  | none => inferInstanceAs (TopologicalSpace ℝ)
  | some p => inferInstanceAs (TopologicalSpace ℚ_[p.1])

/-- `ℚ_v` is a local field. -/
instance instIsLocalFieldRatCompletion : ∀ v, IsLocalField (ratCompletion v)
  | none => isLocalField_real
  | some p => isLocalField_padic p.1

/-- `ℚ → ℚ_v`. -/
instance instAlgebraRatCompletion : ∀ v, Algebra ℚ (ratCompletion v)
  | none => inferInstanceAs (Algebra ℚ ℝ)
  | some p => inferInstanceAs (Algebra ℚ ℚ_[p.1])

/-- `Ω_v` is a field. -/
instance instFieldRatCompletionClosure : ∀ v, Field (ratCompletionClosure v)
  | none => inferInstanceAs (Field ℂ)
  | some p => inferInstanceAs (Field (AlgebraicClosure ℚ_[p.1]))

/-- `ℚ_v → Ω_v`. -/
instance instAlgebraRatCompletionClosure :
    ∀ v, Algebra (ratCompletion v) (ratCompletionClosure v)
  | none => inferInstanceAs (Algebra ℝ ℂ)
  | some p => inferInstanceAs (Algebra ℚ_[p.1] (AlgebraicClosure ℚ_[p.1]))

/-- `Ω_v` is algebraically closed. -/
instance instIsAlgClosedRatCompletionClosure : ∀ v, IsAlgClosed (ratCompletionClosure v)
  | none => inferInstanceAs (IsAlgClosed ℂ)
  | some p => inferInstanceAs (IsAlgClosed (AlgebraicClosure ℚ_[p.1]))

/-- `Ω_v / ℚ_v` is algebraic. -/
instance instIsAlgebraicRatCompletionClosure :
    ∀ v, Algebra.IsAlgebraic (ratCompletion v) (ratCompletionClosure v)
  | none => Algebra.IsAlgebraic.of_finite ℝ ℂ
  | some p => inferInstanceAs (Algebra.IsAlgebraic ℚ_[p.1] (AlgebraicClosure ℚ_[p.1]))

/-- `𝔾_m ×_K L ≅ 𝔾_m` over `L`, the identity on points `(Rˣ)¹`. -/
def torusBaseChangeIso (K L : Type) [Field K] [Field L] [Algebra K L] :
    restrictBase L (torusG K 1) ≅ torusG L 1 :=
  NatIso.ofComponents (fun _ => Iso.refl _) (fun _ => rfl)

end RatPlaces

/-- Agreement with `PiTensorProduct.map`: `(⊗_v a_v)' = ⊗_v a'_v`.
Catalogue: nt-con-product-transfer-mapping-over-a-finite-set-of-valuations-v. -/
theorem productTransfer_tprod {V : Type*} {I SI : V → Type*} [∀ v, AddCommGroup (I v)]
    [∀ v, Module ℂ (I v)] [∀ v, AddCommGroup (SI v)] [∀ v, Module ℂ (SI v)]
    (t : ∀ v, I v →ₗ[ℂ] SI v) (a : ∀ v, I v) :
    productTransfer t (PiTensorProduct.tprod ℂ a) =
        PiTensorProduct.map t (PiTensorProduct.tprod ℂ a) ∧
      productTransfer t (PiTensorProduct.tprod ℂ a) =
        PiTensorProduct.tprod ℂ fun v => t v (a v) :=
  ⟨rfl, PiTensorProduct.map_tprod t a⟩

/-- Local transfers `2·` and `3·` on `ℂ` give `6·` on `ℂ ⊗ ℂ`.
Catalogue: nt-con-product-transfer-mapping-over-a-finite-set-of-valuations-v. -/
theorem productTransfer_fin_two :
    productTransfer (fun v : Fin 2 => (![2, 3] v : ℂ) • (LinearMap.id : ℂ →ₗ[ℂ] ℂ))
      (PiTensorProduct.tprod ℂ fun _ => (1 : ℂ)) =
        (6 : ℂ) • PiTensorProduct.tprod ℂ fun _ => 1 := by
  rw [(productTransfer_tprod _ _).2]
  change PiTensorProduct.tprod ℂ (fun v : Fin 2 => (![2, 3] v : ℂ) • (1 : ℂ)) = _
  rw [MultilinearMap.map_smul_univ, Fin.prod_univ_two]
  norm_num

/-- Agreement with `LinearMap.pi`: the `E`-component of (29.8) is the transfer for `E`.
Catalogue: nt-con-global-transfer-mapping-into-the-product-over-all-endoscopic. -/
theorem collectiveTransfer_apply {V D : Type*} {I : V → Type*} {SI : D → V → Type*}
    [∀ v, AddCommGroup (I v)] [∀ v, Module ℂ (I v)] [∀ E v, AddCommGroup (SI E v)]
    [∀ E v, Module ℂ (SI E v)] (t : ∀ E v, I v →ₗ[ℂ] SI E v) (a : ⨂[ℂ] v, I v) (E : D) :
    collectiveTransfer t a E = LinearMap.pi (fun E => productTransfer (t E)) a E ∧
      collectiveTransfer t a E = productTransfer (t E) a :=
  ⟨rfl, LinearMap.pi_apply _ _ _⟩

/-- For two endoscopic data with local transfers `2·`, `3·` at one place, the second
component of (29.8) on `1` is `3`.
Catalogue: nt-con-global-transfer-mapping-into-the-product-over-all-endoscopic. -/
theorem collectiveTransfer_fin_two :
    collectiveTransfer (V := Fin 1) (D := Fin 2)
      (fun E _ => (![2, 3] E : ℂ) • (LinearMap.id : ℂ →ₗ[ℂ] ℂ))
      (PiTensorProduct.tprod ℂ fun _ => (1 : ℂ)) 1 =
        (3 : ℂ) • PiTensorProduct.tprod ℂ fun _ => 1 := by
  rw [(collectiveTransfer_apply _ _ _).2, (productTransfer_tprod _ _).2]
  change PiTensorProduct.tprod ℂ (fun _ : Fin 1 => (![2, 3] 1 : ℂ) • (1 : ℂ)) = _
  rw [MultilinearMap.map_smul_univ]
  simp

/-- Characterisation: the target of (29.8) is a direct product, not a direct sum: with infinitely
many endoscopic data `E` and nonzero local transfers, the image of a pure tensor has infinitely
many nonzero components.
Catalogue: nt-con-global-transfer-mapping-into-the-product-over-all-endoscopic. -/
theorem collectiveTransfer_support_infinite :
    {E : ℕ | collectiveTransfer (I := fun _ : Unit => ℂ) (SI := fun (_ : ℕ) (_ : Unit) => ℂ)
      (fun _ _ => LinearMap.id) (PiTensorProduct.tprod ℂ fun _ => (1 : ℂ)) E ≠ 0}.Infinite := by
  have h : PiTensorProduct.tprod ℂ (fun _ : Unit => (1 : ℂ)) ≠ 0 := by
    intro h0
    have := congrArg (PiTensorProduct.subsingletonEquiv (R := ℂ) (s := fun _ : Unit => ℂ) ()) h0
    simp at this
  convert Set.infinite_univ (α := ℕ)
  ext E
  simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
  rw [(collectiveTransfer_apply _ _ _).2, (productTransfer_tprod _ _).2]
  simpa using h

end AlgebraicGroup.KGroup.TransferSanity
