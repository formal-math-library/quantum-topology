/-
The Chevalley involution of the Lie algebra of a Cartan matrix.
-/
import Mathlib.Algebra.Lie.SerreConstruction

/-!
# The Chevalley involution

Mathlib's `Matrix.ToLieAlgebra R A` is the Lie algebra over `R` with generators `H i`, `E i`, `F i`
and the relations of Chevalley and Serre for the Cartan matrix `A`. These relations are carried to
each other by the substitution `H i ↦ -H i`, `E i ↦ -F i`, `F i ↦ -E i`, so that it defines an
automorphism of the Lie algebra, the Chevalley involution.

## Main definitions

* `Published.Lie.chevalleyInvolution R A`: the Chevalley involution of `Matrix.ToLieAlgebra R A`.
-/

noncomputable section

open CartanMatrix CartanMatrix.Relations

namespace Published.Lie

variable (R : Type*) [CommRing R] {B : Type*}

/-- The substitution `H i ↦ -H i`, `E i ↦ -F i`, `F i ↦ -E i` on the free Lie algebra over the
generators of the Lie algebra of a Cartan matrix. -/
def chevalleySubst : FreeLieAlgebra R (Generators B) →ₗ⁅R⁆ FreeLieAlgebra R (Generators B) :=
  FreeLieAlgebra.lift R fun
    | .H i => -FreeLieAlgebra.of R (.H i)
    | .E i => -FreeLieAlgebra.of R (.F i)
    | .F i => -FreeLieAlgebra.of R (.E i)

/-- The substitution is its own inverse. -/
theorem chevalleySubst_chevalleySubst (x : FreeLieAlgebra R (Generators B)) :
    chevalleySubst R (chevalleySubst R x) = x := by
  have h : (chevalleySubst R).comp (chevalleySubst R) =
      (LieHom.id : FreeLieAlgebra R (Generators B) →ₗ⁅R⁆ _) := by
    ext (i | i | i) <;> simp [chevalleySubst]
  exact LieHom.congr_fun h x

variable [DecidableEq B] (A : Matrix B B ℤ)

/-- The substitution carries the relations of Chevalley and Serre into the ideal that they
generate. -/
theorem toIdeal_le_comap_chevalleySubst :
    toIdeal R A ≤ (toIdeal R A).comap (chevalleySubst R) := by
  have hs : ∀ {x}, x ∈ toSet R A → x ∈ toIdeal R A := fun hx => LieSubmodule.subset_lieSpan hx
  have had : ∀ (n : ℕ) (x y : FreeLieAlgebra R (Generators B)),
      chevalleySubst R ((LieAlgebra.ad R _ x ^ n) y) =
        (LieAlgebra.ad R _ (chevalleySubst R x) ^ n) (chevalleySubst R y) := by
    intro n x y
    induction n with
    | zero => rfl
    | succ n ih =>
      simp only [pow_succ', Module.End.mul_apply, LieAlgebra.ad_apply, LieHom.map_lie, ih]
  have hneg : ∀ (f : Module.End R (FreeLieAlgebra R (Generators B))) (n : ℕ) (y),
      ((-f) ^ n) y = (-1 : R) ^ n • (f ^ n) y := by
    intro f n y
    rw [← neg_one_smul R f, smul_pow, LinearMap.smul_apply]
  refine LieSubmodule.lieSpan_le.2 ?_
  rintro x (((((⟨⟨i, j⟩, rfl⟩ | ⟨⟨i, j⟩, rfl⟩) | ⟨⟨i, j⟩, rfl⟩) | ⟨⟨i, j⟩, rfl⟩) |
    ⟨⟨i, j⟩, rfl⟩) | ⟨⟨i, j⟩, rfl⟩)
  · have := hs (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ⟨(i, j), rfl⟩)))))
    simpa [HH, chevalleySubst] using this
  · have := hs (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨(j, i), rfl⟩)))))
    by_cases hij : i = j
    · subst hij
      rw [SetLike.mem_coe, LieIdeal.mem_comap, ← neg_mem_iff]
      simpa [EF, chevalleySubst, neg_add_eq_sub] using this
    · rw [SetLike.mem_coe, LieIdeal.mem_comap, ← neg_mem_iff]
      simpa [EF, chevalleySubst, hij, Ne.symm hij] using this
  · have := hs (Or.inl (Or.inl (Or.inr ⟨(i, j), rfl⟩)))
    simpa [HE, HF, chevalleySubst] using this
  · have := hs (Or.inl (Or.inl (Or.inl (Or.inr ⟨(i, j), rfl⟩))))
    simpa [HE, HF, chevalleySubst, sub_eq_add_neg] using this
  · have := (toIdeal R A).smul_mem ((-1) ^ (-A i j).toNat) (hs (Or.inr ⟨(i, j), rfl⟩))
    rw [SetLike.mem_coe, LieIdeal.mem_comap, adE, Function.uncurry_apply_pair, had]
    simpa [adF, chevalleySubst, hneg] using this
  · have := (toIdeal R A).smul_mem ((-1) ^ (-A i j).toNat) (hs (Or.inl (Or.inr ⟨(i, j), rfl⟩)))
    rw [SetLike.mem_coe, LieIdeal.mem_comap, adF, Function.uncurry_apply_pair, had]
    simpa [adE, chevalleySubst, hneg] using this

/-- The **Chevalley involution** `ω` of the Lie algebra over `R` of a Cartan matrix `A`: the
automorphism with `ω (H i) = -H i`, `ω (E i) = -F i` and `ω (F i) = -E i`. It is induced by the
substitution `Published.Lie.chevalleySubst` and is its own inverse.

See more: kolb-quantum-symmetric-kac p.10
Convention: `𝔤` is given by Serre's presentation with one `H i` for each index, which for a symmetrizable matrix is the derived algebra `𝔤'` and in finite type the whole of `𝔤`. -/
def chevalleyInvolution : Matrix.ToLieAlgebra R A ≃ₗ⁅R⁆ Matrix.ToLieAlgebra R A :=
  let ω := Submodule.mapQ (toIdeal R A).toSubmodule (toIdeal R A).toSubmodule
    (chevalleySubst R).toLinearMap (toIdeal_le_comap_chevalleySubst R A)
  { ω with
    map_lie' := by
      rintro ⟨x⟩ ⟨y⟩
      exact congrArg (Submodule.Quotient.mk (p := (toIdeal R A).toSubmodule))
        ((chevalleySubst R).map_lie x y)
    invFun := ω
    left_inv := by
      rintro ⟨x⟩
      exact congrArg (Submodule.Quotient.mk (p := (toIdeal R A).toSubmodule))
        (chevalleySubst_chevalleySubst R x)
    right_inv := by
      rintro ⟨x⟩
      exact congrArg (Submodule.Quotient.mk (p := (toIdeal R A).toSubmodule))
        (chevalleySubst_chevalleySubst R x) }

end Published.Lie
