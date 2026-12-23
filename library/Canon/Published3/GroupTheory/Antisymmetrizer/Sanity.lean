/-
Tests of the antisymmetrizers in the group algebra of a symmetric group.
-/
import Canon.Algebra.Lie.Representation.Invariant
import Canon.Published3.GroupTheory.Antisymmetrizer
import Canon.Skein.Homfly.Idempotent

/-!
# Tests of the antisymmetrizers

* Values: the trivial subgroup gives `1` and the group of two points gives `1 - (0 1)`.
* A permutation of the subgroup multiplies the antisymmetrizer by its sign, on both sides, and the
  square of the antisymmetrizer is its multiple by the order of the subgroup.
* The antisymmetrizer is the only element with this property that is supported in the subgroup and
  has coefficient `1` at the identity.
* On a tensor power it is `q!` times the projector on the antisymmetric tensors.
* It factors along the cosets of a smaller subgroup, and it is the column factor of the Young
  symmetrizer.
-/

namespace Published3.AntisymmetrizerSanity

open Equiv

variable {k : Type*} [CommRing k] {α : Type*} [Fintype α] [DecidableEq α] {Q : Subgroup (Perm α)}

/-- The trivial subgroup gives the unit. -/
theorem antisymmetrizer_bot : antisymmetrizer k (⊥ : Subgroup (Perm α)) = 1 := by
  classical
  rw [antisymmetrizer, Finset.sum_filter]
  simp [Subgroup.mem_bot, MonoidAlgebra.one_def]

/-- For two points: the identity minus the transposition. -/
theorem antisymmetrizer_two : antisymmetrizer k (⊤ : Subgroup (Perm (Fin 2))) =
    1 - MonoidAlgebra.of k _ (swap 0 1) := by
  have h : (Finset.univ : Finset (Perm (Fin 2))) = {1, swap 0 1} := by decide
  rw [antisymmetrizer, Finset.sum_filter]
  simp only [Subgroup.mem_top, if_true]
  rw [h, Finset.sum_pair (by decide)]
  simp [sub_eq_add_neg, MonoidAlgebra.one_def]

/-- A permutation of the subgroup multiplies the antisymmetrizer from the left by its sign. -/
theorem of_mul_antisymmetrizer {σ : Perm α} (hσ : σ ∈ Q) :
    MonoidAlgebra.of k _ σ * antisymmetrizer k Q =
      ((Perm.sign σ : ℤ) : k) • antisymmetrizer k Q := by
  classical
  rw [antisymmetrizer, Finset.mul_sum, Finset.smul_sum]
  refine Finset.sum_bij' (fun τ _ => σ * τ) (fun τ _ => σ⁻¹ * τ) ?_ ?_ ?_ ?_ ?_
  · exact fun τ hτ => by simpa using Q.mul_mem hσ (by simpa using hτ)
  · exact fun τ hτ => by simpa using Q.mul_mem (Q.inv_mem hσ) (by simpa using hτ)
  · exact fun τ _ => inv_mul_cancel_left σ τ
  · exact fun τ _ => mul_inv_cancel_left σ τ
  · intro τ _
    rw [mul_smul_comm, ← map_mul, smul_smul, Perm.sign_mul, ← Int.cast_mul, Units.val_mul,
      ← mul_assoc, ← Units.val_mul, Int.units_mul_self, Units.val_one, one_mul]

/-- A permutation of the subgroup multiplies the antisymmetrizer from the right by its sign. -/
theorem antisymmetrizer_mul_of {σ : Perm α} (hσ : σ ∈ Q) :
    antisymmetrizer k Q * MonoidAlgebra.of k _ σ =
      ((Perm.sign σ : ℤ) : k) • antisymmetrizer k Q := by
  classical
  rw [antisymmetrizer, Finset.sum_mul, Finset.smul_sum]
  refine Finset.sum_bij' (fun τ _ => τ * σ) (fun τ _ => τ * σ⁻¹) ?_ ?_ ?_ ?_ ?_
  · exact fun τ hτ => by simpa using Q.mul_mem (by simpa using hτ) hσ
  · exact fun τ hτ => by simpa using Q.mul_mem (by simpa using hτ) (Q.inv_mem hσ)
  · exact fun τ _ => mul_inv_cancel_right τ σ
  · exact fun τ _ => inv_mul_cancel_right τ σ
  · intro τ _
    rw [smul_mul_assoc, ← map_mul, smul_smul, Perm.sign_mul, ← Int.cast_mul, Units.val_mul,
      mul_comm (Perm.sign τ : ℤ), ← mul_assoc, ← Units.val_mul, Int.units_mul_self, Units.val_one,
      one_mul]

/-- The square of the antisymmetrizer is its multiple by the order of the subgroup. -/
theorem antisymmetrizer_mul_self :
    antisymmetrizer k Q * antisymmetrizer k Q = Nat.card Q • antisymmetrizer k Q := by
  classical
  conv_lhs => enter [1]; rw [antisymmetrizer]
  rw [Finset.sum_mul]
  have h : ∀ τ ∈ Finset.univ.filter (· ∈ Q), ((Perm.sign τ : ℤ) : k) • MonoidAlgebra.of k _ τ *
      antisymmetrizer k Q = antisymmetrizer k Q := by
    intro τ hτ
    rw [smul_mul_assoc, of_mul_antisymmetrizer (by simpa using hτ), smul_smul, ← Int.cast_mul,
      ← Units.val_mul, Int.units_mul_self, Units.val_one, Int.cast_one, one_smul]
  rw [Finset.sum_congr rfl h, Finset.sum_const, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card]

/-- The coefficient of a permutation in an antisymmetrizer. -/
private theorem coeff_antisymmetrizer (σ : Perm α) [Decidable (σ ∈ Q)] :
    (antisymmetrizer k Q).coeff σ = if σ ∈ Q then ((Perm.sign σ : ℤ) : k) else 0 := by
  classical
  rw [antisymmetrizer, MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply, Finset.sum_filter,
    Finset.sum_eq_single σ]
  · simp
  · intro τ _ h
    simp [h]
  · simp

/-- The antisymmetrizer is the only element supported in the subgroup that has coefficient `1` at
the identity and is multiplied by the sign of every permutation of the subgroup. -/
theorem eq_antisymmetrizer {x : MonoidAlgebra k (Perm α)} (hx : ∀ σ ∉ Q, x.coeff σ = 0)
    (h1 : x.coeff 1 = 1)
    (h : ∀ σ ∈ Q, MonoidAlgebra.of k _ σ * x = ((Perm.sign σ : ℤ) : k) • x) :
    x = antisymmetrizer k Q := by
  classical
  refine MonoidAlgebra.coeff_injective (Finsupp.ext fun σ => ?_)
  rw [coeff_antisymmetrizer]
  split_ifs with hσ
  · have := congrArg (fun y => y.coeff 1) (h σ⁻¹ (Q.inv_mem hσ))
    simpa [h1] using this
  · exact hx σ hσ

/-- The permutations of the factors of a tensor power. -/
private noncomputable def permute (R M : Type*) [CommRing R] [AddCommGroup M] [Module R M] (q : ℕ) :
    Representation R (Perm (Fin q)) (PiTensorProduct R fun _ : Fin q => M) where
  toFun σ := (PiTensorProduct.reindex R (fun _ => M) σ).toLinearMap
  map_one' := by
    ext
    simp [Perm.one_def]
  map_mul' σ τ := by
    ext
    simp [Perm.mul_def]
    rfl

/-- On a tensor power the antisymmetrizer of all the permutations of the factors is `q!` times the
projector on the antisymmetric tensors. -/
theorem permute_antisymmetrizer_top (R M : Type*) [CommRing R] [Algebra ℚ R] [AddCommGroup M]
    [Module R M] (q : ℕ) :
    (permute R M q).asAlgebraHom (antisymmetrizer R ⊤) =
      (q.factorial : R) • TensorPower.antisymmetrizer R M q := by
  have h : (q.factorial : R) * algebraMap ℚ R (q.factorial : ℚ)⁻¹ = 1 := by
    rw [← map_natCast (algebraMap ℚ R), ← map_mul, mul_inv_cancel₀ (by positivity), map_one]
  rw [antisymmetrizer, TensorPower.antisymmetrizer, smul_smul, h, one_smul, map_sum,
    Finset.sum_filter]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [if_pos (Subgroup.mem_top σ), map_smul, Representation.asAlgebraHom_of]
  exact Int.cast_smul_eq_zsmul R (Perm.sign σ : ℤ) (permute R M q σ)

/-- The antisymmetrizer factors along the cosets of a smaller subgroup: here every element of `Q` is
the product of exactly one of the representatives `r i` and an element of `Q'`. -/
theorem antisymmetrizer_eq_sum_mul {ι : Type*} [Fintype ι] {Q' : Subgroup (Perm α)}
    (r : ι → Perm α) (hr : Function.Injective fun x : ι × Q' => r x.1 * x.2)
    (hr' : ∀ σ, σ ∈ Q ↔ ∃ x : ι × Q', r x.1 * x.2 = σ) :
    antisymmetrizer k Q =
      (∑ i, ((Perm.sign (r i) : ℤ) : k) • MonoidAlgebra.of k _ (r i)) * antisymmetrizer k Q' := by
  classical
  have h (P : Subgroup (Perm α)) : antisymmetrizer k P =
      ∑ τ : P, ((Perm.sign (τ : Perm α) : ℤ) : k) • MonoidAlgebra.of k _ (τ : Perm α) :=
    Finset.sum_subtype _ (fun τ => by simp) _
  rw [h Q, h Q', Finset.sum_mul_sum, ← Fintype.sum_prod_type']
  refine (Fintype.sum_bijective (fun x : ι × Q' => (⟨r x.1 * x.2, (hr' _).2 ⟨x, rfl⟩⟩ : Q)) ⟨?_, ?_⟩
    _ _ fun x => ?_).symm
  · exact fun x y hxy => hr (congrArg Subtype.val hxy)
  · rintro ⟨σ, hσ⟩
    obtain ⟨x, rfl⟩ := (hr' σ).1 hσ
    exact ⟨x, rfl⟩
  · rw [smul_mul_smul_comm, ← map_mul, Perm.sign_mul, Units.val_mul, Int.cast_mul]

/-- The antisymmetrizer is the column factor of the Young symmetrizer. -/
theorem youngSymmetrizerFin_eq (μ : YoungDiagram) {n : ℕ} (h : μ.cells.card = n) :
    μ.youngSymmetrizerFin k h = (open scoped Classical in
      ∑ ρ with ρ ∈ μ.rowStabilizer h, MonoidAlgebra.of k _ ρ) *
        antisymmetrizer k (μ.columnStabilizer h) :=
  rfl

end Published3.AntisymmetrizerSanity
