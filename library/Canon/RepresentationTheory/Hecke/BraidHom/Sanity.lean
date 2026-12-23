import Canon.RepresentationTheory.Hecke.BraidHom
import Canon.Lemmas.Coxeter.SymmetricGroup

/-!
# Tests for the canonical homomorphism from the braid group to the Hecke algebra

The homomorphism is determined by its values on the generators, and these values are identified
through the regular module of the Hecke algebra: the image of `σ_s` sends the basis vector `δ_w`
to `δ_{sw}` when `sw` is longer than `w` and to `δ_{sw} + (v⁻¹ - v) δ_w` when it is shorter. The
tests then give the image of `σ_s⁻¹`, the quadratic relation, the image of the positive lift of
a reduced word, and what the homomorphism does not do: it kills no generator, it does not kill
the square of a generator (so it does not factor through the Coxeter group), and it separates
`σ_s σ_r` from `σ_r σ_s` when `s` and `r` do not commute, as for the symmetric group on three
letters.
-/

namespace CoxeterSystem.BraidHeckeHomSanity

open LaurentPolynomial

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

/-! ### The defining property -/

/-- The generator `σ_s` goes to the standard generator `h_s`. -/
theorem braidHeckeHom_braidGenerator (i : B) :
    cs.braidHeckeHom (M.braidGenerator i) = cs.heckeUnit i :=
  PresentedGroup.toGroup.of _

/-- The canonical homomorphism is the only homomorphism with these values on the generators. -/
theorem eq_braidHeckeHom (φ : M.BraidGroup →* cs.heckeAlgebraˣ)
    (h : ∀ i, φ (M.braidGenerator i) = cs.heckeUnit i) : φ = cs.braidHeckeHom :=
  CoxeterMatrix.BraidGroup.hom_ext fun i => by rw [h, braidHeckeHom_braidGenerator]

/-! ### The images of the generators on the regular module -/

/-- When `sw` is longer than `w`, the image of `σ_s` sends `δ_w` to `δ_{sw}`. -/
theorem braidHeckeHom_braidGenerator_apply_single_of_lt (i : B) (w : W)
    (h : cs.length w < cs.length (cs.simple i * w)) :
    ((cs.braidHeckeHom (M.braidGenerator i) : cs.heckeAlgebra) :
        Module.End ℤ[T;T⁻¹] (W →₀ ℤ[T;T⁻¹])) (Finsupp.single w 1) =
      Finsupp.single (cs.simple i * w) 1 := by
  have h' : ¬cs.IsLeftDescent w i := fun hd => absurd h (Nat.lt_asymm hd)
  rw [braidHeckeHom_braidGenerator, heckeUnit_apply_single, if_neg h']

/-- When `sw` is shorter than `w`, the image of `σ_s` sends `δ_w` to
`δ_{sw} + (v⁻¹ - v) δ_w`. -/
theorem braidHeckeHom_braidGenerator_apply_single_of_gt (i : B) (w : W)
    (h : cs.length (cs.simple i * w) < cs.length w) :
    ((cs.braidHeckeHom (M.braidGenerator i) : cs.heckeAlgebra) :
        Module.End ℤ[T;T⁻¹] (W →₀ ℤ[T;T⁻¹])) (Finsupp.single w 1) =
      Finsupp.single (cs.simple i * w) 1 +
        (T (-1) - T 1 : ℤ[T;T⁻¹]) • Finsupp.single w (1 : ℤ[T;T⁻¹]) := by
  have h' : cs.IsLeftDescent w i := h
  rw [braidHeckeHom_braidGenerator, heckeUnit_apply_single, if_pos h']

/-- The image of `σ_s` sends `δ_1` to `δ_s`. -/
theorem braidHeckeHom_braidGenerator_apply_single_one (i : B) :
    ((cs.braidHeckeHom (M.braidGenerator i) : cs.heckeAlgebra) :
        Module.End ℤ[T;T⁻¹] (W →₀ ℤ[T;T⁻¹])) (Finsupp.single 1 1) =
      Finsupp.single (cs.simple i) 1 := by
  rw [braidHeckeHom_braidGenerator, heckeUnit_apply_single_one]

/-- The image of `σ_s⁻¹` is `h_s + (v - v⁻¹)`. -/
theorem braidHeckeHom_braidGenerator_inv (i : B) :
    (cs.braidHeckeHom (M.braidGenerator i)⁻¹ : cs.heckeAlgebra) =
      cs.braidHeckeHom (M.braidGenerator i) +
        algebraMap ℤ[T;T⁻¹] cs.heckeAlgebra (T 1 - T (-1)) := by
  rw [map_inv, braidHeckeHom_braidGenerator, heckeUnit_inv_val]

/-- The image of `σ_s⁻¹` sends `δ_1` to `δ_s + (v - v⁻¹) δ_1`. -/
theorem braidHeckeHom_braidGenerator_inv_apply_single_one (i : B) :
    ((cs.braidHeckeHom (M.braidGenerator i)⁻¹ : cs.heckeAlgebra) :
        Module.End ℤ[T;T⁻¹] (W →₀ ℤ[T;T⁻¹])) (Finsupp.single 1 1) =
      Finsupp.single (cs.simple i) 1 +
        (T 1 - T (-1) : ℤ[T;T⁻¹]) • Finsupp.single (1 : W) (1 : ℤ[T;T⁻¹]) := by
  rw [map_inv, braidHeckeHom_braidGenerator, heckeUnit_inv_apply_single_one]

/-- The quadratic relation: the image `h` of `σ_s` satisfies `h² = 1 + (v⁻¹ - v) h`. -/
theorem braidHeckeHom_braidGenerator_sq (i : B) :
    (cs.braidHeckeHom (M.braidGenerator i ^ 2) : cs.heckeAlgebra) =
      1 + algebraMap ℤ[T;T⁻¹] cs.heckeAlgebra (T (-1) - T 1) *
        cs.braidHeckeHom (M.braidGenerator i) := by
  rw [map_pow, braidHeckeHom_braidGenerator, sq, Units.val_mul, heckeUnit_mul_self]

/-! ### What is not killed -/

/-- No generator is killed. -/
theorem braidHeckeHom_braidGenerator_ne_one (i : B) :
    cs.braidHeckeHom (M.braidGenerator i) ≠ 1 := by
  rw [braidHeckeHom_braidGenerator]
  exact cs.heckeUnit_ne_one i

/-- The square of a generator is not killed: the relation `s² = 1` of the Coxeter group does
not hold in the image. -/
theorem braidHeckeHom_braidGenerator_sq_ne_one (i : B) :
    cs.braidHeckeHom (M.braidGenerator i ^ 2) ≠ 1 := by
  rw [map_pow, braidHeckeHom_braidGenerator]
  exact cs.heckeUnit_sq_ne_one i

/-- The images of `σ_s` and `σ_s⁻¹` differ. -/
theorem braidHeckeHom_braidGenerator_inv_ne (i : B) :
    cs.braidHeckeHom (M.braidGenerator i)⁻¹ ≠ cs.braidHeckeHom (M.braidGenerator i) := by
  rw [map_inv, braidHeckeHom_braidGenerator]
  exact cs.heckeUnit_inv_ne i

/-- The canonical homomorphism is not trivial once there is a generator. -/
theorem braidHeckeHom_ne_one [Nonempty B] : cs.braidHeckeHom ≠ 1 := fun h =>
  braidHeckeHom_braidGenerator_ne_one cs (Classical.arbitrary B) (by rw [h, MonoidHom.one_apply])

/-- The canonical homomorphism does not factor through the Coxeter group: no homomorphism from
`W` sends each simple reflection `s` to the image of `σ_s`. -/
theorem not_exists_hom_simple [Nonempty B] :
    ¬∃ ψ : W →* cs.heckeAlgebraˣ,
      ∀ i, ψ (cs.simple i) = cs.braidHeckeHom (M.braidGenerator i) := by
  rintro ⟨ψ, hψ⟩
  have i : B := Classical.arbitrary B
  apply braidHeckeHom_braidGenerator_sq_ne_one cs i
  rw [map_pow, ← hψ, ← map_pow, sq, simple_mul_simple_self, map_one]

/-! ### Positive lifts of reduced words -/

/-- The image of the product of the `σ_s` along a reduced word of `w` sends `δ_1` to `δ_w`: it
is the standard basis element `h_w`. -/
theorem braidHeckeHom_prod_apply_single_one (ω : List B) (hω : cs.IsReduced ω) :
    ((cs.braidHeckeHom (ω.map M.braidGenerator).prod : cs.heckeAlgebra) :
        Module.End ℤ[T;T⁻¹] (W →₀ ℤ[T;T⁻¹])) (Finsupp.single 1 1) =
      Finsupp.single (cs.wordProd ω) 1 := by
  have h : cs.braidHeckeHom (ω.map M.braidGenerator).prod = (ω.map cs.heckeUnit).prod := by
    rw [map_list_prod, List.map_map]
    exact congrArg List.prod (List.map_congr_left fun i _ => braidHeckeHom_braidGenerator cs i)
  rw [h, prod_map_heckeUnit_apply_single_one cs ω hω]

/-- Positive lifts of reduced words with the same image lift the same element of `W`. -/
theorem wordProd_eq_of_braidHeckeHom_eq {ω ω' : List B} (hω : cs.IsReduced ω)
    (hω' : cs.IsReduced ω')
    (h : cs.braidHeckeHom (ω.map M.braidGenerator).prod =
      cs.braidHeckeHom (ω'.map M.braidGenerator).prod) :
    cs.wordProd ω = cs.wordProd ω' := by
  have h1 := braidHeckeHom_prod_apply_single_one cs ω hω
  rw [h, braidHeckeHom_prod_apply_single_one cs ω' hω'] at h1
  exact (Finsupp.single_left_injective one_ne_zero h1).symm

/-- A word in two distinct simple reflections is reduced. -/
theorem isReduced_pair {i j : B} (h : cs.simple i ≠ cs.simple j) : cs.IsReduced [i, j] := by
  have h1 : cs.wordProd [i, j] = cs.simple i * cs.simple j := by
    rw [wordProd_cons, wordProd_singleton]
  rw [IsReduced, h1, List.length_cons, List.length_singleton]
  rcases cs.length_mul_simple (cs.simple i) j with h2 | h2
  · rw [h2, length_simple]
  · exfalso
    rw [length_simple] at h2
    have h3 : cs.simple i * cs.simple j = 1 := cs.length_eq_zero_iff.1 (Nat.succ_injective h2)
    apply h
    rw [eq_comm, ← inv_simple, eq_comm]
    exact eq_inv_of_mul_eq_one_left h3

/-- If `s` and `r` do not commute in `W`, the images of `σ_s σ_r` and `σ_r σ_s` differ. -/
theorem braidHeckeHom_mul_ne {i j : B}
    (h : cs.simple i * cs.simple j ≠ cs.simple j * cs.simple i) :
    cs.braidHeckeHom (M.braidGenerator i * M.braidGenerator j) ≠
      cs.braidHeckeHom (M.braidGenerator j * M.braidGenerator i) := by
  have hij : cs.simple i ≠ cs.simple j := fun e => h (by rw [e])
  intro he
  have h1 := wordProd_eq_of_braidHeckeHom_eq cs (isReduced_pair cs hij)
    (isReduced_pair cs hij.symm)
    (by simpa only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] using he)
  rw [wordProd_cons, wordProd_singleton, wordProd_cons, wordProd_singleton] at h1
  exact h h1

/-! ### The symmetric group on three letters -/

/-- The two simple reflections of the symmetric group on three letters do not commute. -/
theorem perm_simple_mul_ne :
    (Equiv.Perm.coxeterSystem 2).simple 0 * (Equiv.Perm.coxeterSystem 2).simple 1 ≠
      (Equiv.Perm.coxeterSystem 2).simple 1 * (Equiv.Perm.coxeterSystem 2).simple 0 := by
  rw [Equiv.Perm.coxeterSystem_simple, Equiv.Perm.coxeterSystem_simple]
  decide

/-- For the symmetric group on three letters, the images of `σ₁ σ₂` and `σ₂ σ₁` in the Hecke
algebra differ. -/
theorem perm_braidHeckeHom_mul_ne :
    (Equiv.Perm.coxeterSystem 2).braidHeckeHom
        ((CoxeterMatrix.A 2).braidGenerator 0 * (CoxeterMatrix.A 2).braidGenerator 1) ≠
      (Equiv.Perm.coxeterSystem 2).braidHeckeHom
        ((CoxeterMatrix.A 2).braidGenerator 1 * (CoxeterMatrix.A 2).braidGenerator 0) :=
  braidHeckeHom_mul_ne _ perm_simple_mul_ne

/-- For the symmetric group on three letters, the images `h₁`, `h₂` of the two generators
satisfy the braid relation `h₁ h₂ h₁ = h₂ h₁ h₂`. -/
theorem perm_braidHeckeHom_braid :
    (Equiv.Perm.coxeterSystem 2).heckeUnit 0 * (Equiv.Perm.coxeterSystem 2).heckeUnit 1 *
        (Equiv.Perm.coxeterSystem 2).heckeUnit 0 =
      (Equiv.Perm.coxeterSystem 2).heckeUnit 1 * (Equiv.Perm.coxeterSystem 2).heckeUnit 0 *
        (Equiv.Perm.coxeterSystem 2).heckeUnit 1 := by
  have h := congrArg (Equiv.Perm.coxeterSystem 2).braidHeckeHom
    ((CoxeterMatrix.A 2).braidGenerator_braid (i := 0) (i' := 1) rfl)
  simpa only [map_mul, braidHeckeHom_braidGenerator] using h

end CoxeterSystem.BraidHeckeHomSanity
