import Canon.Published.Alexander.FoxCrowellPresentation
import Canon.Published.Alexander.FoxCrowellRelations

/-!
# Tests for the derived module

The map `d` is a crossed homomorphism of the group, and the derived module is universal for crossed
homomorphisms.  For the free group of rank two the derived module is free; for the group of the
trefoil knot and for a group whose Alexander module is not symmetric in `t` and `t⁻¹` it has one
relation, which is computed.
-/

namespace Published.Alexander.FoxCrowellRelationsSanity

open LaurentPolynomial DerivedModule

section General

variable {G : Type*} [Group G] {α ι : Type*} [DecidableEq α] [Finite α]

/-- The map `d` is a crossed homomorphism of `G`: it depends only on the element of `G` for which a
word stands, and it satisfies `d (g h) = d g + t^(φ g) d h`. -/
theorem exists_crossedHom (r : ι → FreeGroup α) (e : PresentedGroup (Set.range r) ≃* G)
    (φ : G →* Multiplicative ℤ) :
    ∃ δ : G → DerivedModule r e φ,
      (∀ v : FreeGroup α, δ (e (PresentedGroup.mk (Set.range r) v)) = d r e φ v) ∧
        ∀ g h : G, δ (g * h) = δ g + (T (φ g).toAdd : ℤ[T;T⁻¹]) • δ h := by
  have hs (g : G) : ∃ v : FreeGroup α, e (PresentedGroup.mk (Set.range r) v) = g := by
    obtain ⟨k, rfl⟩ := e.surjective g
    obtain ⟨v, rfl⟩ := PresentedGroup.mk_surjective _ k
    exact ⟨v, rfl⟩
  choose s hs using hs
  have h (v : FreeGroup α) : d r e φ (s (e (PresentedGroup.mk (Set.range r) v))) = d r e φ v :=
    d_eq_of_mk_eq r e φ (e.injective (hs _))
  refine ⟨fun g => d r e φ (s g), h, fun g k => ?_⟩
  have h1 := h (s g * s k)
  rwa [map_mul, map_mul, hs, hs, d_mul, wordDegree_apply, hs] at h1

/-- **The universal property.**  Every crossed homomorphism of `G` to a module over `ℤ[t, t⁻¹]` is
the composite of `d` with exactly one linear map of the derived module. -/
theorem existsUnique_linearMap (r : ι → FreeGroup α) (e : PresentedGroup (Set.range r) ≃* G)
    (φ : G →* Multiplicative ℤ) {M : Type*} [AddCommGroup M] [Module ℤ[T;T⁻¹] M] (δ : G → M)
    (hδ : ∀ g h : G, δ (g * h) = δ g + (T (φ g).toAdd : ℤ[T;T⁻¹]) • δ h) :
    ∃! f : DerivedModule r e φ →ₗ[ℤ[T;T⁻¹]] M,
      ∀ v : FreeGroup α, f (d r e φ v) = δ (e (PresentedGroup.mk (Set.range r) v)) := by
  have h1 : δ 1 = 0 := by
    have h := hδ 1 1
    rwa [mul_one, map_one, toAdd_one, T_zero, one_smul, left_eq_add] at h
  refine ⟨lift r e φ (fun v => δ (e (PresentedGroup.mk (Set.range r) v)))
    (fun u v => by rw [map_mul, map_mul, hδ, wordDegree_apply])
    (fun i => by rw [PresentedGroup.one_of_mem (Set.mem_range_self i), map_one, h1]),
    lift_d r e φ _ _ _, fun f hf => linearMap_ext r e φ fun j => ?_⟩
  rw [hf, lift_d]

end General

/-- With one relator `v`: the class of a vector in the derived module is zero exactly when the
vector is a multiple of the row of `v`. -/
theorem mk_eq_zero_iff {α : Type*} [DecidableEq α] [Finite α] (v : FreeGroup α)
    (φ : PresentedGroup (Set.range fun _ : Fin 1 => v) →* Multiplicative ℤ) (c : α →₀ ℤ[T;T⁻¹]) :
    (Submodule.Quotient.mk c : DerivedModule _ (MulEquiv.refl _) φ) = 0 ↔
      ∃ a : ℤ[T;T⁻¹], a • wordRow (fun _ : Fin 1 => v) (MulEquiv.refl _) φ v = c := by
  have h : (Set.range fun i => Finsupp.equivFunOnFinite.symm fun j =>
      _root_.Alexander.groupRingHom (Abelianization.lift (φ.comp (MulEquiv.refl _).toMonoidHom))
        (_root_.Alexander.matrix (fun _ : Fin 1 => v) i j)) =
      {wordRow (fun _ : Fin 1 => v) (MulEquiv.refl _) φ v} := by
    rw [funext (matrix_row (fun _ : Fin 1 => v) (MulEquiv.refl _) φ), Set.range_const]
  rw [Submodule.Quotient.mk_eq_zero, h, Submodule.mem_span_singleton]

/-- **The free group** on `x` and `y`, with `x ↦ t`: the derived module is free on `d x` and `d y`,
which are the basis vectors, and `d (x y) = d x + t d y`. -/
theorem d_free (r : Fin 0 → FreeGroup (Fin 2))
    (φ : PresentedGroup (Set.range r) →* Multiplicative ℤ)
    (h0 : φ (PresentedGroup.of 0) = Multiplicative.ofAdd 1) (c : Fin 2 →₀ ℤ[T;T⁻¹]) :
    d r (MulEquiv.refl _) φ (FreeGroup.of 0 * FreeGroup.of 1) = Submodule.Quotient.mk c ↔
      c = Finsupp.single 0 1 + Finsupp.single 1 (T 1) := by
  have h : wordRow r (MulEquiv.refl _) φ (FreeGroup.of 0 * FreeGroup.of 1) =
      Finsupp.single 0 1 + Finsupp.single 1 (T 1) := by
    have hd : wordDegree r (MulEquiv.refl _) φ (FreeGroup.of 0) = Multiplicative.ofAdd 1 := h0
    rw [wordRow_mul, wordRow_of, wordRow_of, hd, toAdd_ofAdd, Finsupp.smul_single, smul_eq_mul,
      mul_one]
  rw [← mk_wordRow, h, Submodule.Quotient.eq, Set.range_eq_empty, Submodule.span_empty,
    Submodule.mem_bot, sub_eq_zero, eq_comm]

/-- **The trefoil knot**: for its group `⟨x, y | x y x = y x y⟩`, both generators being sent to
`t`, the relation of the derived module is `Δ (d x - d y) = 0` with the Alexander polynomial
`Δ = t² - t + 1`. -/
theorem mk_eq_zero_iff_trefoil
    (φ : PresentedGroup (Set.range fun _ : Fin 1 => (FreeGroup.of 0 * FreeGroup.of 1 *
      FreeGroup.of 0 * (FreeGroup.of 1)⁻¹ * (FreeGroup.of 0)⁻¹ * (FreeGroup.of 1)⁻¹ :
        FreeGroup (Fin 2))) →* Multiplicative ℤ)
    (h : ∀ i, φ (PresentedGroup.of i) = Multiplicative.ofAdd 1) (c : Fin 2 →₀ ℤ[T;T⁻¹]) :
    (Submodule.Quotient.mk c : DerivedModule _ (MulEquiv.refl _) φ) = 0 ↔
      c 0 + c 1 = 0 ∧ (T 2 - T 1 + 1 : ℤ[T;T⁻¹]) ∣ c 1 := by
  have hd (i : Fin 2) : wordDegree _ (MulEquiv.refl _) φ (FreeGroup.of i) =
    Multiplicative.ofAdd 1 := h i
  have hrow (i : Fin 2) : wordRow _ (MulEquiv.refl _) φ (FreeGroup.of 0 * FreeGroup.of 1 *
      FreeGroup.of 0 * (FreeGroup.of 1)⁻¹ * (FreeGroup.of 0)⁻¹ * (FreeGroup.of 1)⁻¹) i =
        ![(T 2 - T 1 + 1 : ℤ[T;T⁻¹]), -(T 2 - T 1 + 1)] i := by
    simp only [wordRow_mul, wordRow_inv, wordRow_of, map_mul, map_inv, hd, Finsupp.add_apply,
      Finsupp.neg_apply, Finsupp.smul_apply]
    fin_cases i <;>
    · simp only [toAdd_mul, toAdd_inv, toAdd_ofAdd, smul_eq_mul, Finsupp.single_apply, zero_ne_one,
        one_ne_zero, if_false, if_true, mul_one, mul_zero, add_zero, zero_add, mul_neg, neg_zero,
        ← T_add, Int.reduceAdd, Int.reduceNeg, T_zero, Fin.zero_eta, Fin.mk_one,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      ring
  rw [mk_eq_zero_iff]
  constructor
  · rintro ⟨a, rfl⟩
    rw [Finsupp.smul_apply, Finsupp.smul_apply, hrow, hrow]
    exact ⟨(smul_add a _ _).symm.trans ((congrArg (a • ·) (add_neg_cancel _)).trans (smul_zero a)),
      -a, (mul_neg a _).trans ((neg_mul _ _).symm.trans (mul_comm _ _))⟩
  · rintro ⟨h0, a, ha⟩
    refine ⟨-a, Finsupp.ext fun i => ?_⟩
    rw [Finsupp.smul_apply, hrow]
    fin_cases i
    · exact ((neg_mul a _).trans (congrArg Neg.neg ((mul_comm a _).trans ha.symm))).trans
        (eq_neg_of_add_eq_zero_left h0).symm
    · exact (neg_mul_neg a _).trans ((mul_comm a _).trans ha.symm)

/-- In the group `⟨x, y | x y x⁻¹ = y²⟩` the words `x y x⁻¹` and `y²` stand for the same element,
and `d` has the same value at them. -/
theorem d_baumslagSolitar
    (φ : PresentedGroup (Set.range fun _ : Fin 1 => (FreeGroup.of 0 * FreeGroup.of 1 *
      (FreeGroup.of 0)⁻¹ * (FreeGroup.of 1)⁻¹ * (FreeGroup.of 1)⁻¹ : FreeGroup (Fin 2))) →*
        Multiplicative ℤ) :
    d _ (MulEquiv.refl _) φ (FreeGroup.of 0 * FreeGroup.of 1 * (FreeGroup.of 0)⁻¹) =
      d _ (MulEquiv.refl _) φ (FreeGroup.of 1 * FreeGroup.of 1) :=
  d_eq_of_mk_eq _ _ φ (mul_inv_eq_one.1 (by
    rw [← map_inv, ← map_mul, mul_inv_rev, ← mul_assoc]
    exact PresentedGroup.one_of_mem (Set.mem_range_self 0)))

/-- **An asymmetric example**: the group `⟨x, y | x y x⁻¹ = y²⟩` with `x ↦ t` and `y ↦ 1`.  The
relation of the derived module is `(t - 2) d y = 0`. -/
theorem mk_eq_zero_iff_baumslagSolitar
    (φ : PresentedGroup (Set.range fun _ : Fin 1 => (FreeGroup.of 0 * FreeGroup.of 1 *
      (FreeGroup.of 0)⁻¹ * (FreeGroup.of 1)⁻¹ * (FreeGroup.of 1)⁻¹ : FreeGroup (Fin 2))) →*
        Multiplicative ℤ)
    (h0 : φ (PresentedGroup.of 0) = Multiplicative.ofAdd 1) (h1 : φ (PresentedGroup.of 1) = 1)
    (c : Fin 2 →₀ ℤ[T;T⁻¹]) :
    (Submodule.Quotient.mk c : DerivedModule _ (MulEquiv.refl _) φ) = 0 ↔
      c 0 = 0 ∧ (T 1 - 2 : ℤ[T;T⁻¹]) ∣ c 1 := by
  have hd0 : wordDegree _ (MulEquiv.refl _) φ (FreeGroup.of 0) = Multiplicative.ofAdd 1 := h0
  have hd1 : wordDegree _ (MulEquiv.refl _) φ (FreeGroup.of 1) = 1 := h1
  have hrow (i : Fin 2) : wordRow _ (MulEquiv.refl _) φ (FreeGroup.of 0 * FreeGroup.of 1 *
      (FreeGroup.of 0)⁻¹ * (FreeGroup.of 1)⁻¹ * (FreeGroup.of 1)⁻¹) i =
        ![(0 : ℤ[T;T⁻¹]), T 1 - 2] i := by
    simp only [wordRow_mul, wordRow_inv, wordRow_of, map_mul, map_inv, hd0, hd1, Finsupp.add_apply,
      Finsupp.neg_apply, Finsupp.smul_apply]
    fin_cases i <;>
    · simp only [toAdd_mul, toAdd_inv, toAdd_ofAdd, toAdd_one, smul_eq_mul, Finsupp.single_apply,
        zero_ne_one, one_ne_zero, if_false, if_true, mul_one, mul_zero, add_zero, zero_add, mul_neg,
        neg_zero, ← T_add, Int.reduceAdd, Int.reduceNeg, T_zero, Fin.zero_eta, Fin.mk_one,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      ring
  rw [mk_eq_zero_iff]
  constructor
  · rintro ⟨a, rfl⟩
    rw [Finsupp.smul_apply, Finsupp.smul_apply, hrow, hrow]
    exact ⟨by simp, a, by simp [mul_comm]⟩
  · rintro ⟨h0, a, ha⟩
    refine ⟨a, Finsupp.ext fun i => ?_⟩
    rw [Finsupp.smul_apply, hrow]
    fin_cases i
    · simp [h0]
    · simpa [ha] using mul_comm _ _

end Published.Alexander.FoxCrowellRelationsSanity
