/-
Tests for the tensor product of graded lines.
-/
import Canon.Published2.SuperLine.Tensor

/-!
# Tests for the tensor product of graded lines

* The module of a tensor product is the tensor product of the modules, with its grading: the part of
  degree `k` is spanned by the products of elements whose degrees add up to `k`.
* The tensor product of two isomorphisms acts on both factors.
* Every line has an inverse, its dual in the same degree. The tensor product of two odd lines is
  even.
-/

namespace Published2.SuperLineTensorSanity

open CategoryTheory MonoidalCategory SuperLine TensorProduct

universe u

variable {R : Type u} [CommRing R]

/-- The part of degree `i` of a graded line. -/
def part (L : SuperLine R) (i : ZMod 2) : Submodule R L.line :=
  if i = L.degree then ⊤ else ⊥

/-- The module of a tensor product of lines is the tensor product of their modules. -/
theorem nonempty_line_tensorObj (L M : SuperLine R) :
    Nonempty ((L ⊗ M).line ≃ₗ[R] L.line ⊗[R] M.line) :=
  ⟨.refl R _⟩

/-- The grading of a tensor product of lines: the part of degree `k` is spanned by the products of
the elements of degree `i` of the first line with those of degree `k - i` of the second. -/
theorem iSup_map₂_part (L M : SuperLine R) (k : ZMod 2) :
    ⨆ i, Submodule.map₂ (TensorProduct.mk R L.line M.line) (part L i) (part M (k - i)) =
      part (L ⊗ M) k := by
  have h₁ {i : ZMod 2} (hi : i ≠ L.degree) :
      Submodule.map₂ (TensorProduct.mk R L.line M.line) (part L i) (part M (k - i)) = ⊥ := by
    rw [part, if_neg hi, Submodule.map₂_bot_left]
  refine (le_antisymm (iSup_le fun i => ?_) (le_iSup_of_le L.degree le_rfl)).trans ?_
  · by_cases hi : i = L.degree
    · rw [hi]
    · exact (h₁ hi).trans_le bot_le
  · rw [part, part, part, if_pos rfl]
    have hk : k - L.degree = M.degree ↔ k = (L ⊗ M).degree := sub_eq_iff_eq_add'
    by_cases h : k = (L ⊗ M).degree
    · rw [if_pos (hk.2 h), if_pos h]
      exact TensorProduct.map₂_mk_top_top_eq_top R L.line M.line
    · rw [if_neg (mt hk.1 h), if_neg h, Submodule.map₂_bot_right]

/-- The tensor product of two isomorphisms of lines acts on both factors. -/
theorem tensorHom_tmul {L L' M M' : SuperLine R} (f : L ⟶ L') (g : M ⟶ M') (x : L.line)
    (y : M.line) : (f ⊗ₘ g).iso.hom.hom (x ⊗ₜ[R] y) = f.iso.hom.hom x ⊗ₜ[R] g.iso.hom.hom y :=
  rfl

/-- The tensor product of two odd lines is even. -/
theorem degree_tensorObj_odd {L M : SuperLine R} (hL : L.degree = 1) (hM : M.degree = 1) :
    (L ⊗ M).degree = 0 :=
  (congrArg₂ (· + ·) hL hM : (L ⊗ M).degree = 1 + 1)

/-- Every graded line has an inverse. -/
theorem exists_tensor_inverse (L : SuperLine R) :
    ∃ M : SuperLine R, Nonempty (M ⊗ L ≅ 𝟙_ (SuperLine R)) := by
  have := L.invertible
  exact ⟨⟨.of R (Module.Dual R L.line),
    inferInstanceAs (Module.Invertible R (Module.Dual R L.line)), L.degree⟩,
    ⟨(Groupoid.isoEquivHom _ _).symm ⟨CharTwo.add_self_eq_zero L.degree,
      (Module.Invertible.linearEquiv R L.line).toModuleIso⟩⟩⟩

end Published2.SuperLineTensorSanity
