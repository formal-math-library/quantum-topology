import Canon.Published.Braid.Reversal
import Canon.Published3.Coxeter.ArtinReversal
import Canon.Lemmas.Braid.GarsideDivisors

/-!
# Tests for the reversal of braids

* Reversal fixes the generators and writes every word backwards; these values determine it. It is
  its own inverse.
* It keeps the exponent sum of a braid, inverts its permutation and fixes the Garside element.
* On two strands it is the identity; on three or more it is not, and it is never inversion.
* Reversal followed by inversion exchanges the two crossings.
* The reversal of positive braids is the restriction of the reversal of braids, and the reversal of
  the Artin monoid of type `A`.
-/

namespace Published.Braid.ReversalSanity

open _root_.Braid MulOpposite

/-! ### The braid group -/

/-- Value. Reversal fixes the Artin generators. -/
theorem reversal_σ (n : ℕ) (i : Fin (n - 1)) :
    (reversal n (BraidGroup.σ i)).unop = BraidGroup.σ i := by
  simp [reversal]

/-- Property. Reversal turns the order of a product around. -/
theorem reversal_mul (n : ℕ) (a b : BraidGroup n) :
    (reversal n (a * b)).unop = (reversal n b).unop * (reversal n a).unop := by
  rw [map_mul, unop_mul]

/-- Value. The product of a list of generators goes to the product of the reversed list. -/
theorem reversal_prod (n : ℕ) (l : List (Fin (n - 1))) :
    (reversal n (l.map BraidGroup.σ).prod).unop = (l.reverse.map BraidGroup.σ).prod := by
  induction l with
  | nil => exact congrArg unop (map_one (reversal n))
  | cons i l ih =>
    rw [List.map_cons, List.prod_cons, reversal_mul, ih, reversal_σ, List.reverse_cons,
      List.map_append, List.prod_append, List.map_singleton, List.prod_singleton]

/-- Property. An anti-endomorphism of the braid group that fixes the generators is the
reversal. -/
theorem eq_reversal (n : ℕ) (φ : BraidGroup n →* (BraidGroup n)ᵐᵒᵖ)
    (h : ∀ i, φ (BraidGroup.σ i) = op (BraidGroup.σ i)) (b : BraidGroup n) :
    φ b = reversal n b :=
  DFunLike.congr_fun (BraidGroup.hom_ext (ψ := (reversal n).toMonoidHom) fun i =>
    (h i).trans (unop_injective (reversal_σ n i)).symm) b

/-- Property. Reversal is its own inverse. -/
theorem reversal_reversal (n : ℕ) (b : BraidGroup n) :
    (reversal n (reversal n b).unop).unop = b :=
  (reversal n).left_inv b

/-- Property. A braid and its reversal have the same exponent sum. -/
theorem exponentSum_reversal (n : ℕ) (b : BraidGroup n) :
    BraidGroup.exponentSum n (reversal n b).unop = BraidGroup.exponentSum n b := by
  let φ : BraidGroup n →* Multiplicative ℤ :=
    { toFun := fun b => BraidGroup.exponentSum n (reversal n b).unop
      map_one' := by simp
      map_mul' := fun a b => by rw [reversal_mul, map_mul, mul_comm] }
  exact DFunLike.congr_fun
    (BraidGroup.hom_ext (φ := φ) fun i => congrArg (BraidGroup.exponentSum n) (reversal_σ n i)) b

/-- Property. The permutation of the reversal of a braid is the inverse permutation. -/
theorem toPerm_reversal (n : ℕ) (b : BraidGroup n) :
    BraidGroup.toPerm n (reversal n b).unop = (BraidGroup.toPerm n b)⁻¹ := by
  let φ : BraidGroup n →* Equiv.Perm (Fin n) :=
    { toFun := fun b => (BraidGroup.toPerm n (reversal n b).unop)⁻¹
      map_one' := by simp
      map_mul' := fun a b => by rw [reversal_mul, map_mul, mul_inv_rev] }
  have h : φ = BraidGroup.toPerm n := BraidGroup.hom_ext fun i => by
    have : (φ (BraidGroup.σ i)) = (BraidGroup.toPerm n (BraidGroup.σ i))⁻¹ :=
      congrArg (fun b => (BraidGroup.toPerm n b)⁻¹) (reversal_σ n i)
    rw [this, ← map_inv, BraidGroup.toPerm_σ_inv, BraidGroup.toPerm_σ]
  exact inv_eq_iff_eq_inv.1 (DFunLike.congr_fun h b)

/-- Property. The reversal of a positive braid is positive. -/
theorem reversal_mem_positiveSubmonoid (n : ℕ) {b : BraidGroup n} (hb : b ∈ positiveSubmonoid n) :
    (reversal n b).unop ∈ positiveSubmonoid n := by
  induction hb using Submonoid.closure_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    rw [reversal_σ]
    exact σ_mem_positiveSubmonoid i
  | one => simp
  | mul a b _ _ ha hb =>
    rw [reversal_mul]
    exact mul_mem hb ha

/-- Value. Reversal fixes the Garside element. -/
theorem reversal_garside (n : ℕ) : (reversal n (garside n)).unop = garside n :=
  eq_garside_of_toPerm_eq_revPerm
    (reversal_mem_positiveSubmonoid n (garside_mem_positiveSubmonoid n))
    (by rw [toPerm_reversal, toPerm_garside]; rfl)
    (by rw [exponentSum_reversal, toAdd_exponentSum_garside])

/-- Example. On two strands reversal is the identity. -/
theorem reversal_two (b : BraidGroup 2) : (reversal 2 b).unop = b :=
  BraidGroup.twoEquivInt.injective (exponentSum_reversal 2 b)

/-- Non-example. On three strands reversal moves the product of the two generators. -/
theorem reversal_three_ne :
    (reversal 3 ((BraidGroup.σ 0 : BraidGroup 3) * BraidGroup.σ 1)).unop ≠
      BraidGroup.σ 0 * BraidGroup.σ 1 := by
  rw [reversal_mul, reversal_σ, reversal_σ]
  exact (BraidGroup.σ_zero_mul_σ_one_ne le_rfl).symm

/-- Non-example. Reversal is not inversion. -/
theorem reversal_σ_ne_inv (n : ℕ) (i : Fin (n - 1)) :
    (reversal n (BraidGroup.σ i)).unop ≠ (BraidGroup.σ i)⁻¹ := by
  rw [reversal_σ]
  intro h
  have := congrArg (fun b => Multiplicative.toAdd (BraidGroup.exponentSum n b)) h
  simp only [BraidGroup.toAdd_exponentSum_σ, BraidGroup.toAdd_exponentSum_σ_inv] at this
  omega

/-- Property. Reversal followed by inversion is the automorphism that exchanges the positive and
the negative crossings. -/
theorem exists_crossingSwap (n : ℕ) :
    ∃ φ : BraidGroup n →* BraidGroup n, (∀ i, φ (BraidGroup.σ i) = (BraidGroup.σ i)⁻¹) ∧
      ∀ b, φ b = (reversal n b).unop⁻¹ :=
  ⟨{ toFun := fun b => (reversal n b).unop⁻¹
     map_one' := by simp
     map_mul' := fun a b => by rw [reversal_mul, mul_inv_rev] },
    fun i => congrArg (·⁻¹) (reversal_σ n i), fun _ => rfl⟩

/-! ### The positive braid monoid -/

/-- Value. The reversal of positive braids fixes the generators. -/
theorem positiveReversal_σ (n : ℕ) (i : Fin (n - 1)) :
    (positiveReversal n (PositiveBraidMonoid.σ i)).unop = PositiveBraidMonoid.σ i := by
  simp [positiveReversal]

/-- Property. The reversal of positive braids turns the order of a product around. -/
theorem positiveReversal_mul (n : ℕ) (a b : PositiveBraidMonoid n) :
    (positiveReversal n (a * b)).unop =
      (positiveReversal n b).unop * (positiveReversal n a).unop := by
  rw [map_mul, unop_mul]

/-- Value. The class of a positive word goes to the class of the reversed word. -/
theorem positiveReversal_mk (n : ℕ) (w : FreeMonoid (Fin (n - 1))) :
    (positiveReversal n (PositiveBraidMonoid.mk n w)).unop =
      PositiveBraidMonoid.mk n w.reverse := by
  induction w using FreeMonoid.inductionOn' with
  | one => exact congrArg unop (map_one (positiveReversal n))
  | of_mul i w ih =>
    rw [map_mul, positiveReversal_mul, ih, FreeMonoid.reverse_mul, map_mul]
    exact congrArg _ (positiveReversal_σ n i)

/-- Property. An anti-endomorphism of the positive braid monoid that fixes the generators is the
reversal. -/
theorem eq_positiveReversal (n : ℕ) (φ : PositiveBraidMonoid n →* (PositiveBraidMonoid n)ᵐᵒᵖ)
    (h : ∀ i, φ (PositiveBraidMonoid.σ i) = op (PositiveBraidMonoid.σ i))
    (b : PositiveBraidMonoid n) : φ b = positiveReversal n b :=
  DFunLike.congr_fun (PositiveBraidMonoid.hom_ext (ψ := (positiveReversal n).toMonoidHom) fun i =>
    (h i).trans (unop_injective (positiveReversal_σ n i)).symm) b

/-- Property. The reversal of positive braids is its own inverse. -/
theorem positiveReversal_positiveReversal (n : ℕ) (b : PositiveBraidMonoid n) :
    (positiveReversal n (positiveReversal n b).unop).unop = b :=
  (positiveReversal n).left_inv b

/-- Property. In the braid group, the reversal of a positive braid is its reversal as a braid. -/
theorem toBraidGroup_positiveReversal (n : ℕ) (b : PositiveBraidMonoid n) :
    PositiveBraidMonoid.toBraidGroup n (positiveReversal n b).unop =
      (reversal n (PositiveBraidMonoid.toBraidGroup n b)).unop := by
  induction b using PositiveBraidMonoid.induction_on with
  | h w =>
    rw [positiveReversal_mk]
    induction w using FreeMonoid.inductionOn' with
    | one =>
      rw [map_one, map_one, map_one, unop_one]
      exact map_one _
    | of_mul i w ih =>
      rw [FreeMonoid.reverse_mul, map_mul, map_mul, ih, map_mul, map_mul, reversal_mul,
        FreeMonoid.reverse_of, PositiveBraidMonoid.mk_of, PositiveBraidMonoid.toBraidGroup_σ,
        reversal_σ]

/-- Property. A positive braid and its reversal have the same length. -/
theorem length_positiveReversal (n : ℕ) (b : PositiveBraidMonoid n) :
    PositiveBraidMonoid.length n (positiveReversal n b).unop = PositiveBraidMonoid.length n b := by
  obtain ⟨w, rfl⟩ := PositiveBraidMonoid.mk_surjective n b
  rw [positiveReversal_mk, PositiveBraidMonoid.length_mk, PositiveBraidMonoid.length_mk,
    FreeMonoid.length_reverse]

/-- Property. The reversal of positive braids is the reversal of the Artin monoid of type `A`. -/
theorem positiveReversal_typeA {n : ℕ}
    (e : Published3.Coxeter.ArtinMonoid (CoxeterMatrix.A n) ≃* PositiveBraidMonoid (n + 1))
    (he : ∀ i : Fin n, e (.generator _ i) = PositiveBraidMonoid.σ (n := n + 1) i)
    (x : Published3.Coxeter.ArtinMonoid (CoxeterMatrix.A n)) :
    (positiveReversal (n + 1) (e x)).unop = e x.reverse := by
  have h : (positiveReversal (n + 1)).toMonoidHom.comp e.toMonoidHom =
      (MonoidHom.op e.toMonoidHom).comp
        (Published3.Coxeter.ArtinMonoid.reversalHom (CoxeterMatrix.A n)) :=
    PresentedMonoid.ext _ fun i => unop_injective <| by
      change (positiveReversal (n + 1) (e (.generator _ i))).unop = e (.generator _ i)
      rw [he]
      exact positiveReversal_σ (n + 1) i
  exact congrArg unop (DFunLike.congr_fun h x)

/-- Non-example. On three strands the reversal of positive braids moves the product of the two
generators. -/
theorem positiveReversal_three_ne :
    (positiveReversal 3
      ((PositiveBraidMonoid.σ 0 : PositiveBraidMonoid 3) * PositiveBraidMonoid.σ 1)).unop ≠
      PositiveBraidMonoid.σ 0 * PositiveBraidMonoid.σ 1 := by
  intro h
  have := congrArg (PositiveBraidMonoid.toBraidGroup 3) h
  rw [toBraidGroup_positiveReversal, map_mul, PositiveBraidMonoid.toBraidGroup_σ,
    PositiveBraidMonoid.toBraidGroup_σ] at this
  exact reversal_three_ne this

end Published.Braid.ReversalSanity
