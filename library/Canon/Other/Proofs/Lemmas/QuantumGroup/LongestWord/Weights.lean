import Canon.Other.Proofs.Lemmas.QuantumGroup.RMatrixExistence
import Canon.Other.Proofs.Lemmas.QuantumGroup.WeylAntisymmetric

/-!
# The longest element on weights

The reflections of a word act on weights compatibly with their action on the root lattice. In
finite type they keep the invariant form, and a word of the longest element sends `2ρ` to `-2ρ`.

## Main definitions

* `Canon.CartanDatum.weightWord`: the product of the simple reflections of a word, on weights.
-/

noncomputable section

open Finsupp

namespace Canon.CartanDatum

variable {I : Type*} (D : CartanDatum I)

/-- The product of the simple reflections of a word, acting on weights. -/
def weightWord (w : List I) : (I → ℤ) ≃ₗ[ℤ] (I → ℤ) :=
  (w.map D.weightLattice.reflection).prod

@[simp] lemma weightWord_nil (μ : I → ℤ) : D.weightWord [] μ = μ := rfl

@[simp] lemma weightWord_cons (i : I) (w : List I) (μ : I → ℤ) :
    D.weightWord (i :: w) μ = D.weightLattice.reflection i (D.weightWord w μ) := rfl

/-- The product of the reflections of a word is in the Weyl group. -/
lemma weightWord_mem_weylGroup (w : List I) : D.weightWord w ∈ D.weightLattice.weylGroup :=
  Subgroup.list_prod_mem _ fun x hx => by
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hx
    exact Subgroup.subset_closure ⟨i, rfl⟩

/-- The map from the root lattice to weights is equivariant for the products of reflections. -/
lemma rootHom_wordProd : ∀ (w : List I) (x : I →₀ ℤ),
    D.weightLattice.rootHom (D.wordProd w x) = D.weightWord w (D.weightLattice.rootHom x)
  | [], _ => rfl
  | i :: w, x => by
    rw [wordProd_cons, LinearEquiv.mul_apply, weightWord_cons, ← rootHom_wordProd w x,
      simpleReflection_eq_sub_single, map_sub, RootDatum.rootHom_single,
      RootDatum.reflection_apply]
    exact congrArg (fun c : ℤ => _ - c • _) (D.weightLattice_rootHom_apply _ i).symm

/-- A word followed by its reverse fixes every weight. -/
lemma weightWord_reverse_apply : ∀ (w : List I) (μ : I → ℤ),
    D.weightWord w (D.weightWord w.reverse μ) = μ
  | [], _ => rfl
  | i :: w, μ => by
    rw [List.reverse_cons, show D.weightWord (w.reverse ++ [i]) =
      D.weightWord w.reverse * D.weightWord [i] by simp [weightWord],
      LinearEquiv.mul_apply, weightWord_cons, weightWord_reverse_apply w, weightWord_cons,
      weightWord_nil]
    exact RootDatum.reflection_reflection _ i μ

variable {D}

variable [Fintype I]

/-- In finite type the simple reflections keep the invariant form on weights. -/
lemma IsFiniteType.weightForm_reflection (h : D.IsFiniteType) (i : I) (μ ν : I → ℤ) :
    D.weightForm (D.weightLattice.reflection i μ) (D.weightLattice.reflection i ν) =
      D.weightForm μ ν := by
  classical
  have hsm : ∀ (x : I → ℤ) (c : ℤ) (y : I → ℤ),
      D.weightForm x (c • y) = c * D.weightForm x y := fun x c y =>
    map_zsmul (AddMonoidHom.mk' (D.weightForm x) (D.weightForm_add_right x)) c y |>.trans
      (zsmul_eq_mul _ _)
  have hlin : ∀ x y, D.weightForm x (D.weightLattice.reflection i y) =
      D.weightForm x y - y i * ((D.d i * x i : ℚ) / D.symmetriserGcd) := fun x y => by
    rw [RootDatum.reflection_apply, sub_eq_add_neg, weightForm_add_right, ← neg_smul, hsm,
      h.weightForm_root]
    simp [weightLattice, LinearMap.proj_apply]
    ring
  rw [hlin, D.weightForm_comm (D.weightLattice.reflection i μ), hlin, D.weightForm_comm ν,
    RootDatum.reflection_apply]
  simp [weightLattice, LinearMap.proj_apply, D.a_self]
  ring

/-- In finite type products of simple reflections keep the exponent of the form. -/
lemma IsFiniteType.weightExponent_weightWord (h : D.IsFiniteType) :
    ∀ (w : List I) (μ ν : I → ℤ),
      D.weightExponent (D.weightWord w μ) (D.weightWord w ν) = D.weightExponent μ ν
  | [], _, _ => rfl
  | i :: w, μ, ν => by
    rw [weightWord_cons, weightWord_cons]
    refine Int.cast_injective (α := ℚ) ?_
    rw [weightExponent_cast, h.weightForm_reflection, ← weightExponent_cast,
      h.weightExponent_weightWord w]

/-- The exponent against an element of the root lattice is the pairing with it. -/
lemma IsFiniteType.gcd_mul_weightExponent_rootHom (h : D.IsFiniteType) (μ : I → ℤ)
    (x : I →₀ ℤ) :
    (D.symmetriserGcd : ℤ) * D.weightExponent μ (D.weightLattice.rootHom x) =
      D.weightDenominator * D.weightPairing μ x := by
  rcases isEmpty_or_nonempty I with hI | hI
  · have hx : x = 0 := Finsupp.ext fun i => isEmptyElim i
    simp [hx, show D.weightExponent μ 0 = 0 by simpa using D.weightExponent_add_right μ 0 0]
  refine Int.cast_injective (α := ℚ) ?_
  push_cast
  rw [weightExponent_cast, h.weightForm_rootHom]
  have : (D.symmetriserGcd : ℚ) ≠ 0 := Nat.cast_ne_zero.2 D.symmetriserGcd_pos.ne'
  field_simp

end Canon.CartanDatum

end
