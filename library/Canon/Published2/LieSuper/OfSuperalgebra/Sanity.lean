/-
Tests for Lie superalgebras in associative superalgebras.
-/
import Canon.Lemmas.Links2.LieSuper.Ideal
import Canon.LieSuper.Basic.Sanity
import Canon.LieSuper.Classical
import Canon.Published2.LieSuper.OfSuperalgebra
import Canon.Published2.LieSuper.SpecialLinear

/-!
# Tests for Lie superalgebras in associative superalgebras

The superalgebra of matrices gives `gl(m|n)`, and its matrices of supertrace zero give `sl(m|n)`;
brackets in `gl(1|1)`; an ideal is a subalgebra.
-/

namespace Published2.LieSuper.OfSuperalgebraSanity

open Matrix LieSuperalgebraB

section OfSuperalgebra

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A] (𝒜 : ZMod 2 → Submodule R A)
  [GradedAlgebra 𝒜]

/-- Value. The bracket of homogeneous elements of degrees `i` and `j`. -/
theorem ofSuperalgebra_bracket {i j : ZMod 2} {x y : A} (hx : x ∈ 𝒜 i) (hy : y ∈ 𝒜 j) :
    (ofSuperalgebra 𝒜).bracket x y = x * y - (-1 : R) ^ (i.val * j.val) • (y * x) :=
  _root_.LieSuper.superCommutator_of_mem hx hy

/-- Value. Two odd elements have their anticommutator as bracket. -/
theorem ofSuperalgebra_bracket_odd {x y : A} (hx : x ∈ 𝒜 1) (hy : y ∈ 𝒜 1) :
    (ofSuperalgebra 𝒜).bracket x y = x * y + y * x := by
  rw [ofSuperalgebra_bracket 𝒜 hx hy]
  simp [ZMod.val_one]

/-- Value. The degrees are those of the superalgebra. -/
theorem ofSuperalgebra_part : (ofSuperalgebra 𝒜).part = 𝒜 := rfl

end OfSuperalgebra

/-- Example. The superalgebra of `2 × 2` matrices with one even and one odd basis vector gives
`gl(1|1)`. -/
theorem ofSuperalgebra_gl11 :
    (ofSuperalgebra (parityPart (R := ℚ) Witness.deg11)).IsIsomorphic Sanity.gl11 := by
  refine ⟨LinearEquiv.refl ℚ _, fun _ _ hx => hx, fun x y => ?_⟩
  obtain ⟨a, ha, b, hb, rfl⟩ := Sanity.exists_even_add_odd Sanity.gl11 x
  obtain ⟨c, hc, d, hd, rfl⟩ := Sanity.exists_even_add_odd Sanity.gl11 y
  have h := fun {i j : ZMod 2} {x y : Matrix (Fin 2) (Fin 2) ℚ} =>
    ofSuperalgebra_bracket (parityPart (R := ℚ) Witness.deg11) (i := i) (j := j) (x := x) (y := y)
  simp only [LinearEquiv.refl_apply, map_add, LinearMap.add_apply,
    Sanity.gl11_bracket_of_mem ha hc, Sanity.gl11_bracket_of_mem ha hd,
    Sanity.gl11_bracket_of_mem hb hc, Sanity.gl11_bracket_of_mem hb hd,
    h ha hc, h ha hd, h hb hc, h hb hd]

section Subalgebra

variable {R L : Type*} [CommRing R] [AddCommGroup L] [Module R L] (g : LieSuperalgebraB R L)

/-- Value. The bracket of a subalgebra is the bracket of the whole algebra. -/
theorem subalgebra_bracket {V : Submodule R L} (h : IsSubalgebra g V) (x y : V) :
    ((subalgebra g h).bracket x y : L) = g.bracket x y := rfl

/-- Value. An element of a subalgebra has the degree that it has in the whole algebra. -/
theorem mem_subalgebra_part {V : Submodule R L} (h : IsSubalgebra g V) (i : ZMod 2) (x : V) :
    x ∈ (subalgebra g h).part i ↔ (x : L) ∈ g.part i := Iff.rfl

/-- Property. A graded ideal is a subalgebra, and both give it the same structure of a Lie
superalgebra. -/
theorem subalgebra_eq_ofIdeal {I : Submodule R L} (h : g.IsIdeal I) :
    subalgebra g ⟨h.1, fun x _ y hy => h.2 x y hy⟩ = ofIdeal g h := rfl

end Subalgebra

/-- Example. The matrices of supertrace zero form a subalgebra. -/
theorem isSubalgebra_specialLinear {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    (ε : ι → ZMod 2) :
    IsSubalgebra (ofSuperalgebra (parityPart (R := R) ε)) (specialLinear R ε) :=
  ⟨ker_supertrace_graded ε, ker_supertrace_closed ε⟩

/-- Example. The matrices of supertrace zero are the Lie superalgebra `sl(m|n)`. -/
theorem subalgebra_isSl (R : Type*) [CommRing R] (m n : ℕ) :
    (subalgebra _ (isSubalgebra_specialLinear (R := R) (blockParity (Fin m) (Fin n)))).IsSl m n :=
  ⟨ker_supertrace_closed _, ker_supertrace_graded _, LinearMap.id, Function.surjective_id,
    fun _ => Subtype.ext_iff, fun _ _ hx => hx, fun _ _ _ h => Subtype.ext h⟩

end Published2.LieSuper.OfSuperalgebraSanity
