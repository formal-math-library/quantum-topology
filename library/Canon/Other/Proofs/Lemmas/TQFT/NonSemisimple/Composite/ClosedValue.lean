import Canon.Other.Proofs.Lemmas.Manifold.EulerCharacteristic
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Composite.ComponentsExistence
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Composite.ComponentsUnique
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.DiffeomorphRefl

/-!
# The value of closed decorated cobordisms is a function of the diffeomorphism class

When the invariant of admissible connected triples exists uniquely and is invariant under
diffeomorphisms, every closed decorated cobordism has exactly one value, and diffeomorphic ones
have the same.

## Main results

* `Canon.DecoratedCobordism.IsZValue.of_isDiffeomorphic`
* `Canon.DecoratedCobordism.existsUnique_isZValue`
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Canon

variable {r : ℕ} [r.AtLeastTwo]

/-- Diffeomorphic triples have manifolds with the same Betti numbers. -/
theorem ColouredTriple.IsDiffeomorphic.bettiNumber_eq {X Y : ColouredTriple r}
    (h : X.IsDiffeomorphic Y) (k : ℕ) :
    bettiNumber ℚ k X.manifold.carrier = bettiNumber ℚ k Y.manifold.carrier := by
  obtain ⟨φ, -⟩ := h
  exact bettiNumber_congr ℚ φ.toHomeomorph.toHomotopyEquiv k

namespace DecoratedCobordism

variable {C C' : DecoratedCobordism (DecoratedSurface.empty r) (DecoratedSurface.empty r)}

/-- Corresponding pieces give the same product of normalising constants and invariants. -/
private theorem value_congr {n n' : ℕ} {Y : Fin n → ColouredTriple r}
    {Y' : Fin n' → ColouredTriple r} (e : Fin n ≃ Fin n')
    (hd : ∀ i, (Y i).IsDiffeomorphic (Y' (e i))) {x : Fin n → ℂ} {x' : Fin n' → ℂ}
    (hx : ∀ i, x' (e i) = x i) (w : ℤ) :
    cgpDelta r ^ w * cgpEta r ^ n *
        cgpLambda r ^ (∑ i, (bettiNumber ℚ 1 (Y i).manifold.carrier).toNat) * ∏ i, x i =
      cgpDelta r ^ w * cgpEta r ^ n' *
        cgpLambda r ^ (∑ i, (bettiNumber ℚ 1 (Y' i).manifold.carrier).toNat) * ∏ i, x' i := by
  rw [← e.sum_comp fun i ↦ (bettiNumber ℚ 1 (Y' i).manifold.carrier).toNat,
    ← e.prod_comp x']
  simp only [← (hd _).bettiNumber_eq, hx]
  rw [congrArg (cgpEta r ^ ·) (show n = n' by simpa using Fintype.card_congr e)]

/-- Diffeomorphic closed decorated cobordisms have the same values, when the invariant of
admissible connected triples is invariant under diffeomorphisms. -/
theorem IsZValue.of_isDiffeomorphic
    (hI : ∀ (X Y : ColouredTriple r) (x : ℂ), X.IsDiffeomorphic Y → X.IsExtendedCGPInvariant x →
      Y.IsExtendedCGPInvariant x)
    (hd : C.IsDiffeomorphic C') {z : ℂ} (hz : C.IsZValue z) : C'.IsZValue z := by
  obtain ⟨n, Y, ι, x, h, hx, rfl⟩ := hz
  obtain ⟨n', Y', ι', h', -⟩ := C'.exists_isComponentDecomposition
  obtain ⟨e, he⟩ := h.exists_equiv_isDiffeomorphic hd h'
  refine ⟨n', Y', ι', x ∘ e.symm, h', fun k ↦ ?_, ?_⟩
  · have := he (e.symm k)
    rw [e.apply_symm_apply] at this
    exact hI _ _ _ this (hx _)
  · rw [← hd.1]
    exact value_congr e he (fun i ↦ congrArg x (e.symm_apply_apply i)) _

/-- A closed decorated cobordism has exactly one value, when the invariant of admissible connected
triples exists uniquely and is invariant under diffeomorphisms. -/
theorem existsUnique_isZValue
    (hE : ∀ X : ColouredTriple r, ConnectedSpace X.manifold.carrier → X.IsAdmissible →
      ∃! x, X.IsExtendedCGPInvariant x)
    (hI : ∀ (X Y : ColouredTriple r) (x : ℂ), X.IsDiffeomorphic Y → X.IsExtendedCGPInvariant x →
      Y.IsExtendedCGPInvariant x)
    (C : DecoratedCobordism (DecoratedSurface.empty r) (DecoratedSurface.empty r)) :
    ∃! z, C.IsZValue z := by
  obtain ⟨n, Y, ι, h, hadm⟩ := C.exists_isComponentDecomposition
  choose x hx using fun i ↦ (hE (Y i) (h.connectedSpace i) (hadm i)).exists
  refine ⟨_, ⟨n, Y, ι, x, h, hx, rfl⟩, ?_⟩
  rintro _ ⟨n', Y', ι', x', h', hx', rfl⟩
  obtain ⟨e, he⟩ := h.exists_equiv_isDiffeomorphic C.isDiffeomorphic_refl h'
  exact (value_congr e he (fun i ↦ (hE _ (h'.connectedSpace _) (h'.isAdmissible _)).unique
    (hx' _) (hI _ _ _ (he i) (hx i))) _).symm

end DecoratedCobordism

end Canon

end
