import Canon.Published.Coxeter.DehnTwist.Sanity
import Canon.Published.Coxeter.DehnTwistRepresentation

/-!
# The representation of Crisp and Paris: examples
-/

namespace Published.Coxeter.CrispParis.Sanity

open CategoryTheory

universe u

variable {S : Type u} [LinearOrder S] {M : CoxeterMatrix S}
  (hM : ∀ s t, s ≠ t → M s t = 2 ∨ M s t = 3)

/-- The generator at `s` acts by the Dehn twist at `s`. -/
theorem representation_braidGenerator (s : S) :
    representation hM (M.braidGenerator s) = twist M s 1 :=
  PresentedGroup.toGroup.of _

/-- The `m`-th power of the generator at `s` acts by the `m`-th power of the Dehn twist at `s`. -/
theorem representation_braidGenerator_zpow (s : S) (m : ℤ) :
    representation hM (M.braidGenerator s ^ m) = twist M s m := by
  rw [map_zpow, representation_braidGenerator, ← twist_eq_zpow]

/-- If `s` is joined to another vertex, then the generator at `s` has infinite order, and the
representation is injective on its powers. -/
theorem representation_zpow_injective {s t : S} (h : M s t = 3) (hne : s ≠ t) :
    Function.Injective fun m : ℤ => representation hM (M.braidGenerator t ^ m) := by
  intro m n k
  simp only [representation_braidGenerator_zpow] at k
  exact twist_injective h hne k

/-- If there is an edge from `s` to `t`, then the product of the generators at `s` and `t` sends the
loop `α_s` to the conjugate `β_{s,t} α_t β_{s,t}⁻¹` of `α_t`. -/
theorem representation_mul_alpha {s t : S} (h : IsJoined M s t) :
    (representation hM (M.braidGenerator s * M.braidGenerator t)).hom.map (alpha M s) =
      beta h ≫ alpha M t ≫ inv (beta h) := by
  change act M s 1 (act M t 1 (alpha M s)) = _
  simp [act_alpha, act_beta, twistAlpha, twistBeta, act_comp, act_inv, before_one h.1 h.2,
    after_neg_one h.1 h.2, before_of_not, after_of_not, h.2.not_gt]

/-- The entries of the Coxeter matrix of type `Aₙ` off the diagonal are `2` or `3`. -/
theorem typeA_entry (n : ℕ) (s t : Fin n) (h : s ≠ t) :
    CoxeterMatrix.A n s t = 2 ∨ CoxeterMatrix.A n s t = 3 := by
  simp only [CoxeterMatrix.A, Matrix.of_apply, if_neg h]
  split_ifs <;> simp

/-- The Artin group of type `A₂`, the braid group on three strands, acts non-trivially. -/
theorem representation_typeA_ne_one : representation (typeA_entry 2) ≠ 1 := by
  intro k
  refine twist_typeA_ne_one ?_
  rw [← representation_braidGenerator (typeA_entry 2), k]
  rfl

end Published.Coxeter.CrispParis.Sanity
