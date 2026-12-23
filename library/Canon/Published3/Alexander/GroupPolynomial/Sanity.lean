import Canon.Published3.Alexander.GroupPolynomial
import Canon.Lemmas.Alexander.Split
import Canon.Lemmas.Alexander.TorusKnot
import Canon.Lemmas.RingTheory.ModuleOrderLaurent
import Canon.RingTheory.ModuleOrder.Sanity
import Canon.TwistedAlexander.Basic.Witnesses.Group
import Canon.Alexander.Module.Sanity

/-!
# Tests for the Alexander polynomials of a group
-/

namespace Published3.IsGroupAlexanderPolynomial.Sanity

open LaurentPolynomial SemidirectProduct

variable {G : Type*} [Group G] (φ : G →* Multiplicative ℤ) (hφ : Function.Surjective φ)

/-- **Existence.** Every group with a surjection onto the integers has an Alexander
polynomial. -/
theorem exists_isGroupAlexanderPolynomial :
    ∃ Δ : ℤ[T;T⁻¹], IsGroupAlexanderPolynomial φ hφ Δ :=
  Module.exists_isOrder_laurent_int _

/-- **Uniqueness.** Two Alexander polynomials of one pair `(G, φ)` differ by a unit `± T ^ k`, and
every such multiple is an Alexander polynomial again. -/
theorem iff_exists_eq_mul_T {Δ : ℤ[T;T⁻¹]} (h : IsGroupAlexanderPolynomial φ hφ Δ)
    (Δ' : ℤ[T;T⁻¹]) :
    IsGroupAlexanderPolynomial φ hφ Δ' ↔ ∃ k : ℤ, Δ' = Δ * T k ∨ Δ' = -(Δ * T k) := by
  constructor
  · exact fun h' => Module.isOrder_laurent_int_unique h h'
  · rintro ⟨k, rfl | rfl⟩
    · rw [mul_comm]
      exact Module.IsOrderB.unit_mul h (isUnit_T k)
    · rw [mul_comm, ← neg_mul]
      exact Module.IsOrderB.unit_mul h (isUnit_T k).neg

/-- The Alexander polynomials of the infinite cyclic group are the units. -/
theorem int_iff_isUnit (Δ : ℤ[T;T⁻¹]) :
    IsGroupAlexanderPolynomial (MonoidHom.id (Multiplicative ℤ)) Function.surjective_id Δ ↔
      IsUnit Δ := by
  have := Alexander.Sanity.subsingleton_module_int
  exact Module.isOrder_iff_isUnit_of_subsingleton

/-- **Semidirect products.** For a module `M` over the Laurent polynomials, the Alexander
polynomials of the group `M ⋊ ℤ`, in which `1 : ℤ` acts on `M` as `T`, are the orders of `M`. -/
theorem semidirect_iff (M : Type*) [AddCommGroup M] [Module ℤ[T;T⁻¹] M] (Δ : ℤ[T;T⁻¹]) :
    IsGroupAlexanderPolynomial
        (rightHom : Multiplicative M ⋊[Alexander.monomialAut M] Multiplicative ℤ →*
          Multiplicative ℤ) rightHom_surjective Δ ↔
      Module.IsOrderB ℤ[T;T⁻¹] M Δ :=
  ⟨fun h => h.map_linearEquiv (Alexander.Module.ofSplitModule M),
    fun h => h.map_linearEquiv (Alexander.Module.ofSplitModule M).symm⟩

/-- For every Laurent polynomial `p`, the Alexander polynomials of the group
`ℤ[T, T⁻¹] / (p) ⋊ ℤ` are the unit multiples of `p`.  For `p = T - 2` this is the
Baumslag–Solitar group `⟨a, t | t a t⁻¹ = a²⟩`. -/
theorem cyclic_iff_associated (p Δ : ℤ[T;T⁻¹]) :
    IsGroupAlexanderPolynomial
        (rightHom : Multiplicative (ℤ[T;T⁻¹] ⧸ Ideal.span {p}) ⋊[Alexander.monomialAut _]
          Multiplicative ℤ →* Multiplicative ℤ) rightHom_surjective Δ ↔
      Associated Δ p := by
  rw [semidirect_iff, (Module.isOrder_quotient_span_singleton p).iff_associated]
  exact Associated.comm

/-- The polynomial is an order, not a generator of the annihilator: for the direct sum of two
copies of `ℤ[T, T⁻¹] / (p)` it is `p ^ 2`. -/
theorem cyclic_sq (p : ℤ[T;T⁻¹]) :
    IsGroupAlexanderPolynomial
      (rightHom : Multiplicative (Fin 2 → ℤ[T;T⁻¹] ⧸ Ideal.span {p}) ⋊[Alexander.monomialAut _]
        Multiplicative ℤ →* Multiplicative ℤ) rightHom_surjective (p ^ 2) := by
  rw [semidirect_iff]
  have h := Module.isOrder_pi_quotient_span_singleton (fun _ : Fin 2 => p)
  rwa [Fin.prod_const] at h

/-- The only Alexander polynomial of the group `ℤ[T, T⁻¹] ⋊ ℤ`, in which `1 : ℤ` acts as
multiplication by `T`, is `0`. Its projection onto the integers is not its abelianisation. -/
theorem free_iff_eq_zero (Δ : ℤ[T;T⁻¹]) :
    IsGroupAlexanderPolynomial
        (rightHom : Multiplicative ℤ[T;T⁻¹] ⋊[Alexander.monomialAut _] Multiplicative ℤ →*
          Multiplicative ℤ) rightHom_surjective Δ ↔
      Δ = 0 := by
  rw [semidirect_iff, Module.isOrder_zero_of_faithfulSMul.iff_associated, Associated.comm]
  exact associated_zero_iff_eq_zero _

/-- **Torus knots.** For coprime nonzero `p` and `q`, the Alexander polynomials of the group
`⟨x, y | x ^ p = y ^ q⟩` with `x ↦ q` and `y ↦ p` are the Laurent polynomials `Δ` for which
`Δ (T ^ p - 1) (T ^ q - 1)` is `(T ^ (p q) - 1) (T - 1)` up to a unit. -/
theorem torusGroup_iff {p q : ℤ} (h : IsCoprime p q) (hp : p ≠ 0) (hq : q ≠ 0)
    (Δ : ℤ[T;T⁻¹]) :
    IsGroupAlexanderPolynomial (Alexander.torusGroupHom p q) (Alexander.surjective_torusGroupHom h)
        Δ ↔
      Associated (Δ * ((T p - 1) * (T q - 1))) ((T (p * q) - 1) * (T 1 - 1)) :=
  Alexander.isOrder_module_torusGroupHom_iff h hp hq Δ

/-- **The polynomials of a space.** The Alexander polynomials of a path connected space with
infinite cyclic first homology, for instance of a knot complement, are those of its fundamental
group, for the surjections onto the integers whose kernel is the commutator subgroup. -/
theorem isAlexanderPolynomial_iff (C : Type*) [TopologicalSpace C] (Δ : ℤ[T;T⁻¹]) :
    Alexander.IsAlexanderPolynomial C Δ ↔
      PathConnectedSpace C ∧
        ∃ (x : C) (φ : FundamentalGroup C x →* Multiplicative ℤ) (hφ : Function.Surjective φ),
          φ.ker = commutator (FundamentalGroup C x) ∧ IsGroupAlexanderPolynomial φ hφ Δ :=
  Iff.rfl

/-- **Homology of the group.** The Alexander polynomials of `(G, φ)` are the orders of the first
homology of `G` with coefficients in the Laurent polynomials, on which `G` acts through `φ`; there
`T` acts by the inverse conjugation. -/
theorem iff_isGroupPolynomial {π : Type} [Group π] (φ : π →* Multiplicative ℤ)
    (hφ : Function.Surjective φ) (Δ : ℤ[T;T⁻¹]) :
    IsGroupAlexanderPolynomial φ hφ (invert Δ) ↔
      TwistedAlexanderB.IsGroupPolynomial φ (Representation.trivial ℤ _ ℤ) 1 Δ :=
  (TwistedAlexanderB.isGroupPolynomial_one_iff_isOrder_alexanderModule φ hφ Δ).symm

/-- Replacing `φ` by `-φ` replaces the Alexander polynomial `Δ(T)` by `Δ(T⁻¹)`. -/
theorem inv_iff (Δ : ℤ[T;T⁻¹]) :
    IsGroupAlexanderPolynomial φ⁻¹ (Alexander.surjective_inv hφ) Δ ↔
      IsGroupAlexanderPolynomial φ hφ (invert Δ) :=
  (Alexander.isOrder_inv_iff φ hφ (Alexander.surjective_inv hφ) Δ).symm

/-- The Alexander polynomials depend only on the isomorphism class of the pair `(G, φ)`. -/
theorem congr {H : Type*} [Group H] (ψ : H →* Multiplicative ℤ) (hψ : Function.Surjective ψ)
    (e : G ≃* H) (he : ψ.comp e.toMonoidHom = φ) (Δ : ℤ[T;T⁻¹]) :
    IsGroupAlexanderPolynomial φ hφ Δ ↔ IsGroupAlexanderPolynomial ψ hψ Δ :=
  Alexander.isOrder_congr φ hφ ψ hψ e he Δ

/-- The Baumslag–Solitar group `ℤ[T, T⁻¹] / (T - 2) ⋊ ℤ` has the Alexander polynomial `T - 2`, and
neither `1` nor `0` is one; nor is `2 T - 1`, the polynomial for the opposite surjection. -/
theorem baumslagSolitar :
    (∀ Δ ∈ ({1, 0, 2 * T 1 - 1} : Set ℤ[T;T⁻¹]), ¬ IsGroupAlexanderPolynomial
        (rightHom : Multiplicative (ℤ[T;T⁻¹] ⧸ Ideal.span {(T 1 - 2 : ℤ[T;T⁻¹])})
          ⋊[Alexander.monomialAut _] Multiplicative ℤ →* Multiplicative ℤ) rightHom_surjective Δ) ∧
      IsGroupAlexanderPolynomial
        (rightHom : Multiplicative (ℤ[T;T⁻¹] ⧸ Ideal.span {(T 1 - 2 : ℤ[T;T⁻¹])})
          ⋊[Alexander.monomialAut _] Multiplicative ℤ →* Multiplicative ℤ) rightHom_surjective
        (T 1 - 2) := by
  refine ⟨fun Δ hΔ h => ?_, (cyclic_iff_associated _ _).2 (Associated.refl _)⟩
  rw [cyclic_iff_associated] at h
  have h2 := h.map (eval₂ (Int.castRingHom (ZMod 5)) (⟨2, 3, by decide, by decide⟩ : (ZMod 5)ˣ))
  have h1 := h.map (eval₂ (RingHom.id ℤ) (1 : ℤˣ))
  rw [map_sub, eval₂_T, map_ofNat] at h1 h2
  rcases hΔ with rfl | rfl | rfl
  · simp at h2
    exact absurd h2 (by decide)
  · simp at h1
  · rw [map_sub, map_mul, eval₂_T, map_ofNat] at h2
    simp at h2
    exact absurd h2 (by decide)

end Published3.IsGroupAlexanderPolynomial.Sanity
