/-
Tests for the Temperley–Lieb algebras with two loop values.
-/
import Canon.TemperleyLieb.Shaded
import Canon.Lemmas.TemperleyLieb.ShadedAlgebra

namespace TemperleyLiebB.ShadedTLSanity

open TemperleyLiebB

universe u

variable {k : Type u} [CommRing k] (δ₁ δ₂ : k) {n : ℕ}

/-! ### The relations of the generators -/

/-- The square of a generator at an even place, counted from `0`, is `δ₁` times the generator:
the source's `E_i² = δ₁ E_i` for odd `i`. -/
theorem gen_mul_self_of_even (i : ℕ) (h : i + 1 < n) (hi : Even i) :
    ShadedTL.gen k δ₁ δ₂ i h * ShadedTL.gen k δ₁ δ₂ i h = δ₁ • ShadedTL.gen k δ₁ δ₂ i h := by
  rw [ShadedTL.gen_mul_self, if_pos hi]

/-- The square of a generator at an odd place, counted from `0`, is `δ₂` times the generator:
the source's `E_i² = δ₂ E_i` for even `i`. -/
theorem gen_mul_self_of_odd (i : ℕ) (h : i + 1 < n) (hi : Odd i) :
    ShadedTL.gen k δ₁ δ₂ i h * ShadedTL.gen k δ₁ δ₂ i h = δ₂ • ShadedTL.gen k δ₁ δ₂ i h := by
  rw [ShadedTL.gen_mul_self, if_neg (Nat.not_even_iff_odd.mpr hi)]

/-- Neighbouring generators: `E_i E_{i+1} E_i = E_i`. -/
theorem gen_mul_gen_succ_mul_gen (i : ℕ) (h : i + 2 < n) :
    ShadedTL.gen k δ₁ δ₂ i (by omega) * ShadedTL.gen k δ₁ δ₂ (i + 1) h *
      ShadedTL.gen k δ₁ δ₂ i (by omega) = ShadedTL.gen k δ₁ δ₂ i (by omega) :=
  ShadedTL.gen_mul_gen_mul_gen i (i + 1) _ h (Or.inl rfl)

/-- Neighbouring generators: `E_{i+1} E_i E_{i+1} = E_{i+1}`. -/
theorem gen_succ_mul_gen_mul_gen_succ (i : ℕ) (h : i + 2 < n) :
    ShadedTL.gen k δ₁ δ₂ (i + 1) h * ShadedTL.gen k δ₁ δ₂ i (by omega) *
      ShadedTL.gen k δ₁ δ₂ (i + 1) h = ShadedTL.gen k δ₁ δ₂ (i + 1) h :=
  ShadedTL.gen_mul_gen_mul_gen (i + 1) i h _ (Or.inr rfl)

/-- Generators that are not neighbours commute. -/
theorem gen_mul_gen_comm (i j : ℕ) (hj : j + 1 < n) (hij : i + 1 < j) :
    ShadedTL.gen k δ₁ δ₂ i (by omega) * ShadedTL.gen k δ₁ δ₂ j hj =
      ShadedTL.gen k δ₁ δ₂ j hj * ShadedTL.gen k δ₁ δ₂ i (by omega) :=
  ShadedTL.gen_mul_gen_comm i j hj hij

/-- The generators generate the algebra. -/
theorem adjoin_gen_eq_top :
    Algebra.adjoin k {x : ShadedTL k δ₁ δ₂ n | ∃ (i : ℕ) (hi : i + 1 < n),
      x = ShadedTL.gen k δ₁ δ₂ i hi} = ⊤ :=
  ShadedTL.adjoin_gen_eq_top

/-- When the loop values are units, the generators divided by their loop values are
idempotents. -/
theorem normalized_gen_mul_self (i : ℕ) (h : i + 1 < n) (u : k)
    (hu : u * (if Even i then δ₁ else δ₂) = 1) :
    (u • ShadedTL.gen k δ₁ δ₂ i h) * (u • ShadedTL.gen k δ₁ δ₂ i h) =
      u • ShadedTL.gen k δ₁ δ₂ i h := by
  rw [smul_mul_smul_comm, ShadedTL.gen_mul_self, smul_smul, mul_assoc, hu, mul_one]

/-- Rescaled generators `e_i = u₁ E_i` at even places and `e_i = u₂ E_i` at odd places satisfy
`e_i e_{i+1} e_i = u₁ u₂ e_i`; with `u₁ = δ₁⁻¹` and `u₂ = δ₂⁻¹` these are the source's relations
of the idempotents, which depend only on the product `δ₁ δ₂`. -/
theorem rescaled_gen_mul_gen_mul_gen (i : ℕ) (h : i + 2 < n) (u₁ u₂ : k) :
    ((if Even i then u₁ else u₂) • ShadedTL.gen k δ₁ δ₂ i (by omega)) *
        ((if Even i then u₂ else u₁) • ShadedTL.gen k δ₁ δ₂ (i + 1) h) *
        ((if Even i then u₁ else u₂) • ShadedTL.gen k δ₁ δ₂ i (by omega)) =
      (u₁ * u₂) • ((if Even i then u₁ else u₂) • ShadedTL.gen k δ₁ δ₂ i (by omega)) := by
  rw [smul_mul_smul_comm, smul_mul_smul_comm, gen_mul_gen_succ_mul_gen, smul_smul]
  congr 1
  split_ifs <;> ring

/-! ### The diagram basis -/

/-- The unit is the diagram of `n` vertical strands. -/
theorem one_eq_basis_id : (1 : ShadedTL k δ₁ δ₂ n) = ShadedTL.basis k δ₁ δ₂ n (Diagram.id n) :=
  ShadedTL.basis_id.symm

/-- The rank of the algebra on `n` strands is the `n`-th Catalan number. -/
theorem finrank_eq_catalan [Nontrivial k] : Module.finrank k (ShadedTL k δ₁ δ₂ n) = catalan n := by
  rw [Module.finrank_eq_card_basis (ShadedTL.basis k δ₁ δ₂ n), card_diagram_self]

/-- The diagram on three strands with an arc between the bottom points `1`, `2`, an arc between
the top points `0`, `1`, and a strand from the bottom point `0` to the top point `2`. -/
def hook : Diagram 3 3 :=
  ⟨fun x => match x with
    | Sum.inl 0 => Sum.inr 2
    | Sum.inl 1 => Sum.inl 2
    | Sum.inl 2 => Sum.inl 1
    | Sum.inr 0 => Sum.inr 1
    | Sum.inr 1 => Sum.inr 0
    | Sum.inr 2 => Sum.inl 0, by decide⟩

/-- In a product the left factor is on top: on three strands the first generator times the
second is the diagram with its arc on top at the first two points and its arc on the bottom at
the last two. -/
theorem gen_zero_mul_gen_one :
    ShadedTL.gen k δ₁ δ₂ 0 (by norm_num : 0 + 1 < 3) * ShadedTL.gen k δ₁ δ₂ 1 (by norm_num) =
      ShadedTL.basis k δ₁ δ₂ 3 hook := by
  have h : (Diagram.cupCap 1 (by norm_num : 1 + 1 < 3)).comp
      (Diagram.cupCap 0 (by norm_num : 0 + 1 < 3)) = hook := by decide
  rw [ShadedTL.gen, ShadedTL.gen, ShadedTL.basis_mul_basis_of_loops_eq_zero (by decide), h]

/-- The algebra on three strands is not commutative. -/
theorem gen_zero_mul_gen_one_ne [Nontrivial k] :
    ShadedTL.gen k δ₁ δ₂ 0 (by norm_num : 0 + 1 < 3) * ShadedTL.gen k δ₁ δ₂ 1 (by norm_num) ≠
      ShadedTL.gen k δ₁ δ₂ 1 (by norm_num) * ShadedTL.gen k δ₁ δ₂ 0 (by norm_num) := by
  rw [ShadedTL.gen, ShadedTL.gen, ShadedTL.basis_mul_basis_of_loops_eq_zero (by decide),
    ShadedTL.basis_mul_basis_of_loops_eq_zero (by decide)]
  exact fun h => absurd ((ShadedTL.basis k δ₁ δ₂ 3).injective h) (by decide)

/-! ### Loops of the two kinds -/

/-- The diagram on four strands with two nested arcs on the bottom and two nested arcs on top. -/
def nest : Diagram 4 4 :=
  ⟨fun x => match x with
    | Sum.inl 0 => Sum.inl 3
    | Sum.inl 1 => Sum.inl 2
    | Sum.inl 2 => Sum.inl 1
    | Sum.inl 3 => Sum.inl 0
    | Sum.inr 0 => Sum.inr 3
    | Sum.inr 1 => Sum.inr 2
    | Sum.inr 2 => Sum.inr 1
    | Sum.inr 3 => Sum.inr 0, by decide⟩

/-- The square of the nested diagram closes two nested loops: the inner one lies around an
unshaded region and the outer one around a shaded region, so the factor is `δ₁ δ₂`. -/
theorem nest_mul_nest :
    ShadedTL.basis k δ₁ δ₂ 4 nest * ShadedTL.basis k δ₁ δ₂ 4 nest =
      (δ₁ * δ₂) • ShadedTL.basis k δ₁ δ₂ 4 nest := by
  rw [ShadedTL.basis_mul_basis]
  have h1 : nest.shadedLoops nest = (1, 1) := by decide
  have h2 : nest.comp nest = nest := by decide
  rw [h1, h2, pow_one, pow_one]

/-- Two loops side by side around shaded regions: on four strands the product of the first and
the third generator has square `δ₁ ^ 2` times itself. -/
theorem gen_zero_mul_gen_two_sq :
    (ShadedTL.gen k δ₁ δ₂ 0 (by norm_num : 0 + 1 < 4) * ShadedTL.gen k δ₁ δ₂ 2 (by norm_num)) *
        (ShadedTL.gen k δ₁ δ₂ 0 (by norm_num) * ShadedTL.gen k δ₁ δ₂ 2 (by norm_num)) =
      δ₁ ^ 2 • (ShadedTL.gen k δ₁ δ₂ 0 (by norm_num) * ShadedTL.gen k δ₁ δ₂ 2 (by norm_num)) := by
  have hc := gen_mul_gen_comm (k := k) δ₁ δ₂ (n := 4) 0 2 (by norm_num) (by norm_num)
  have h0 := gen_mul_self_of_even (k := k) δ₁ δ₂ (n := 4) 0 (by norm_num) (by decide)
  have h2 := gen_mul_self_of_even (k := k) δ₁ δ₂ (n := 4) 2 (by norm_num) (by decide)
  calc _ = (ShadedTL.gen k δ₁ δ₂ 0 (by norm_num : 0 + 1 < 4) * ShadedTL.gen k δ₁ δ₂ 0 (by norm_num)) *
        (ShadedTL.gen k δ₁ δ₂ 2 (by norm_num) * ShadedTL.gen k δ₁ δ₂ 2 (by norm_num)) := by
        rw [mul_assoc, ← mul_assoc (ShadedTL.gen k δ₁ δ₂ 2 _), ← hc, mul_assoc, ← mul_assoc]
    _ = _ := by rw [h0, h2, smul_mul_smul_comm, pow_two]

/-! ### Values over `ℚ` with `δ₁ = 2` and `δ₂ = 3` -/

/-- On two strands the square of the generator is `δ₁ = 2` times the generator. -/
theorem gen_zero_mul_self_two :
    ShadedTL.gen ℚ 2 3 0 (Nat.lt_succ_self 1) * ShadedTL.gen ℚ 2 3 0 (Nat.lt_succ_self 1) =
      (2 : ℚ) • ShadedTL.gen ℚ 2 3 0 (Nat.lt_succ_self 1) :=
  gen_mul_self_of_even 2 3 0 _ (by decide)

/-- On three strands the square of the first generator is `δ₁ = 2` times the generator. -/
theorem gen_zero_mul_self_three :
    ShadedTL.gen ℚ 2 3 0 (by decide : 0 + 1 < 3) * ShadedTL.gen ℚ 2 3 0 (by decide : 0 + 1 < 3) =
      (2 : ℚ) • ShadedTL.gen ℚ 2 3 0 (by decide : 0 + 1 < 3) :=
  gen_mul_self_of_even 2 3 0 _ (by decide)

/-- On three strands the square of the second generator is `δ₂ = 3` times the generator. -/
theorem gen_one_mul_self_three :
    ShadedTL.gen ℚ 2 3 1 (Nat.lt_succ_self 2) * ShadedTL.gen ℚ 2 3 1 (Nat.lt_succ_self 2) =
      (3 : ℚ) • ShadedTL.gen ℚ 2 3 1 (Nat.lt_succ_self 2) :=
  gen_mul_self_of_odd 2 3 1 _ (by decide)

/-- The square of the first generator is not `δ₂ = 3` times the generator: the two loop values
are not interchangeable. -/
theorem gen_zero_mul_self_two_ne :
    ShadedTL.gen ℚ 2 3 0 (Nat.lt_succ_self 1) * ShadedTL.gen ℚ 2 3 0 (Nat.lt_succ_self 1) ≠
      (3 : ℚ) • ShadedTL.gen ℚ 2 3 0 (Nat.lt_succ_self 1) := by
  rw [gen_zero_mul_self_two, ShadedTL.gen]
  intro h
  have := congrArg (fun x => (ShadedTL.basis ℚ 2 3 2).repr x (Diagram.cupCap 0 (by norm_num))) h
  simp at this

/-- On three strands the first generator times the second is the diagram with an arc between
the top points `0`, `1`, an arc between the bottom points `1`, `2` and a strand from the bottom
point `0` to the top point `2`: the left factor of a product is on top. -/
theorem gen_zero_mul_gen_one_three :
    ShadedTL.gen ℚ 2 3 0 (by decide : 0 + 1 < 3) * ShadedTL.gen ℚ 2 3 1 (Nat.lt_succ_self 2) =
      ShadedTL.basis ℚ 2 3 3 ⟨fun x => match x with
        | Sum.inl 0 => Sum.inr 2
        | Sum.inl 1 => Sum.inl 2
        | Sum.inl 2 => Sum.inl 1
        | Sum.inr 0 => Sum.inr 1
        | Sum.inr 1 => Sum.inr 0
        | Sum.inr 2 => Sum.inl 0, by decide⟩ :=
  gen_zero_mul_gen_one 2 3

/-! ### One loop value -/

/-- With `δ₁ = δ₂ = δ` the algebra is the Temperley–Lieb algebra with loop value `δ`, by an
isomorphism that matches the diagram bases and the generators. -/
theorem exists_algEquiv_TL (δ : k) :
    ∃ e : ShadedTL k δ δ n ≃ₐ[k] TL k δ n,
      (∀ D, e (ShadedTL.basis k δ δ n D) = TL.basis k δ n D) ∧
        ∀ (i : ℕ) (h : i + 1 < n), e (ShadedTL.gen k δ δ i h) = TL.gen k δ i h :=
  ⟨ShadedTL.equivTL k n δ, ShadedTL.equivTL_basis δ, ShadedTL.equivTL_gen δ⟩

end TemperleyLiebB.ShadedTLSanity
