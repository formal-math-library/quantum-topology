import Canon.Lemmas.Hopf.Sweedler
import Canon.Published3.Algebra.PBWBasisOver
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.LinearAlgebra.Dimension.Free

/-!
# Tests for PBW bases over a group

* `Published3.PBWBasisOverTests.isPBWBasisOver_iff`: over the trivial group this is a PBW basis.
* `Published3.PBWBasisOverTests.isPBWBasisOver_monoidAlgebra`: one generator that commutes with the
  group.
* `Published3.PBWBasisOverTests.isPBWBasisOver_sweedler`: Sweedler's Hopf algebra.
* `Published3.PBWBasisOverTests.not_isPBWBasisOver_sweedler`: wrong heights are excluded.
* `Published3.PBWBasisOverTests.finrank_eq`: the dimension.
-/

namespace Published3.PBWBasisOverTests

variable {k Γ A ι : Type*} [CommRing k] [Ring A] [Algebra k A] [Group Γ] [Fintype ι] [LinearOrder ι]

/-- Over the trivial group a PBW basis is the usual one. -/
theorem isPBWBasisOver_iff [Unique Γ] (γ : Γ →* A) (x : ι → A) (N : ι → ℕ∞) :
    IsPBWBasisOver k γ x N ↔ IsPBWBasis k x N := by
  have hγ (g : Γ) : γ g = 1 := by rw [Subsingleton.elim g 1, map_one]
  refine ⟨fun ⟨b, hb⟩ => ⟨b.reindex (Equiv.prodUnique _ _), fun a => ?_⟩,
    fun ⟨b, hb⟩ => ⟨b.reindex (Equiv.prodUnique _ _).symm, fun a g => ?_⟩⟩
  · rw [Module.Basis.reindex_apply]
    exact (hb a default).trans (by rw [hγ, mul_one])
  · rw [Module.Basis.reindex_apply, hγ, mul_one]
    exact hb a

/-- The dimension is the product of the heights and of the order of the group. -/
theorem finrank_eq [StrongRankCondition k] {γ : Γ →* A} {x : ι → A} {N : ι → ℕ}
    (h : IsPBWBasisOver k γ x fun i => N i) : Module.finrank k A = (∏ i, N i) * Nat.card Γ := by
  obtain ⟨b, -⟩ := h
  let e : {a : ι → ℕ // ∀ i, (a i : ℕ∞) < N i} ≃ ∀ i, Fin (N i) :=
    (Equiv.subtypeEquivRight fun a => forall_congr' fun i => Nat.cast_lt).trans
      (Equiv.subtypePiEquivPi.trans (Equiv.piCongrRight fun i => Fin.equivSubtype.symm))
  rw [Module.finrank_eq_nat_card_basis b, Nat.card_prod, Nat.card_congr e, Nat.card_pi]
  simp

/-- An ordered monomial in one element is a power. -/
theorem orderedMonomial_one (x : A) (a : Fin 1 → ℕ) : orderedMonomial (fun _ => x) a = x ^ a 0 := by
  simp [orderedMonomial, Finset.univ_unique]

/-- The polynomials in one variable with coefficients in the group algebra. -/
theorem isPBWBasisOver_monoidAlgebra : IsPBWBasisOver k
    ((MonoidAlgebra.of k (Multiplicative ℕ × Γ)).comp (MonoidHom.inr _ Γ))
    (fun _ : Fin 1 => MonoidAlgebra.of k (Multiplicative ℕ × Γ) (Multiplicative.ofAdd 1, 1)) ⊤ := by
  let e : Multiplicative ℕ × Γ ≃ {a : Fin 1 → ℕ // ∀ i, (a i : ℕ∞) < (⊤ : Fin 1 → ℕ∞) i} × Γ :=
    (Multiplicative.toAdd.trans ((Equiv.funUnique (Fin 1) ℕ).symm.trans
      (Equiv.subtypeUnivEquiv fun a i => ENat.natCast_lt_top _).symm)).prodCongr (Equiv.refl Γ)
  refine ⟨(MonoidAlgebra.basis (Multiplicative ℕ × Γ) k).reindex e, fun a g => ?_⟩
  rw [Module.Basis.reindex_apply, orderedMonomial_one, MonoidAlgebra.basis_apply, ← map_pow]
  change MonoidAlgebra.of k (Multiplicative ℕ × Γ) _ =
    MonoidAlgebra.of k _ _ * MonoidAlgebra.of k _ _
  rw [← map_mul]
  refine congrArg _ (Prod.ext ?_ ?_)
  · simp [e, ← ofAdd_nsmul]
  · simp [e]

/-- Sweedler's Hopf algebra of dimension four has the basis `1`, `g`, `x`, `x g`. -/
theorem isPBWBasisOver_sweedler : ∃ γ : ℤˣ →* Hopf.Sweedler k, γ (-1) = Hopf.Sweedler.g ∧
    IsPBWBasisOver k γ (fun _ : Fin 1 => Hopf.Sweedler.x) fun _ => 2 := by
  let γ : ℤˣ →* Hopf.Sweedler k :=
    { toFun u := if u = 1 then 1 else Hopf.Sweedler.g
      map_one' := if_pos rfl
      map_mul' u v := by
        obtain rfl | rfl := Int.units_eq_one_or u <;> obtain rfl | rfl := Int.units_eq_one_or v <;>
          simp }
  let f : Fin 4 → {a : Fin 1 → ℕ // ∀ i, (a i : ℕ∞) < 2} × ℤˣ :=
    ![(⟨fun _ => 0, fun _ => by simp⟩, 1), (⟨fun _ => 0, fun _ => by simp⟩, -1),
      (⟨fun _ => 1, fun _ => by simp⟩, 1), (⟨fun _ => 1, fun _ => by simp⟩, -1)]
  have hf : f.Bijective := by
    refine ⟨fun i j h => ?_, fun ⟨a, u⟩ => ?_⟩
    · fin_cases i <;> fin_cases j <;> simp_all [f, funext_iff]
    · have ha (n : ℕ) (hn : a.1 0 = n) : a.1 = fun _ => n :=
        funext fun i => by rw [Subsingleton.elim i 0, hn]
      have h₂ : a.1 0 < 2 := by exact_mod_cast a.2 0
      obtain h | h : a.1 0 = 0 ∨ a.1 0 = 1 := by omega
      · obtain rfl | rfl := Int.units_eq_one_or u
        exacts [⟨0, Prod.ext (Subtype.ext (ha 0 h).symm) rfl⟩,
          ⟨1, Prod.ext (Subtype.ext (ha 0 h).symm) rfl⟩]
      · obtain rfl | rfl := Int.units_eq_one_or u
        exacts [⟨2, Prod.ext (Subtype.ext (ha 1 h).symm) rfl⟩,
          ⟨3, Prod.ext (Subtype.ext (ha 1 h).symm) rfl⟩]
  refine ⟨γ, by simp [γ], (Hopf.Sweedler.basis.unitsSMul ![1, 1, 1, -1]).reindex
    (Equiv.ofBijective f hf), fun a g => ?_⟩
  obtain ⟨i, hi⟩ := hf.2 (a, g)
  rw [Module.Basis.reindex_apply, ← hi, Equiv.ofBijective_symm_apply_apply, orderedMonomial_one]
  obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 hi
  fin_cases i <;> simp [f, γ, Module.Basis.unitsSMul_apply]

/-- The height of `x` in Sweedler's Hopf algebra is not three, since `x ^ 2 = 0`. -/
theorem not_isPBWBasisOver_sweedler [Nontrivial k] (γ : ℤˣ →* Hopf.Sweedler k) :
    ¬ IsPBWBasisOver k γ (fun _ : Fin 1 => Hopf.Sweedler.x) fun _ => 3 := fun ⟨b, hb⟩ => by
  refine b.ne_zero (⟨fun _ => 2, fun _ => by norm_num⟩, 1) ((hb _ _).trans ?_)
  rw [orderedMonomial_one]
  simp [pow_two]

end Published3.PBWBasisOverTests
