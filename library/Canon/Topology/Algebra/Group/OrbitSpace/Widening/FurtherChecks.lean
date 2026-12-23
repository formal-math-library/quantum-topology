import Mathlib.Algebra.Algebra.Subalgebra.Basic
import Mathlib.Algebra.Group.ConjFinite
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions

namespace OrbitSpaceWidening.FurtherChecks

variable {k G : Type*} [Field k] [Group G]

/-- An element `z` of the group algebra `k[G]` (Mathlib's `MonoidAlgebra k G`) is central
exactly when its coefficient function is a class function: `z (g x g⁻¹) = z x` for all
`g, x`. This is the description of the centre of the group algebra used in the source.
Width: any field `k` and any group `G`, not only `ℂ` and a finite `G`; the product is the
convolution for the counting measure.
See more: Topological quantum field theories from compact Lie groups, §2, p. 6.
Catalogue: qt-def-group-algebra-4. -/
theorem mem_center_iff_conj (z : MonoidAlgebra k G) :
    z ∈ Subalgebra.center k (MonoidAlgebra k G) ↔
      ∀ g x : G, z.coeff (g * x * g⁻¹) = z.coeff x := by
  rw [Subalgebra.mem_center_iff]
  constructor
  · intro h g x
    have hgx := congrArg (fun w : MonoidAlgebra k G => w.coeff (g * x))
      (h (MonoidAlgebra.single g 1))
    simp only [MonoidAlgebra.coeff_single_mul_apply, MonoidAlgebra.coeff_mul_single_apply,
      one_mul, mul_one, inv_mul_cancel_left] at hgx
    exact hgx.symm
  · intro h b
    induction b using MonoidAlgebra.induction_on with
    | of g =>
      ext x
      simp only [MonoidAlgebra.of_apply, MonoidAlgebra.coeff_single_mul_apply,
        MonoidAlgebra.coeff_mul_single_apply, one_mul, mul_one]
      rw [← h g (g⁻¹ * x), mul_inv_cancel_left]
    | add x y hx hy => rw [add_mul, mul_add, hx, hy]
    | smul r x hx => rw [smul_mul_assoc, mul_smul_comm, hx]

/-- A central element of `k[G]` has equal coefficients at conjugate elements.
See more: Topological quantum field theories from compact Lie groups, §2, p. 6.
Catalogue: qt-def-group-algebra-4. -/
theorem coeff_eq_of_isConj {z : MonoidAlgebra k G}
    (hz : z ∈ Subalgebra.center k (MonoidAlgebra k G)) {a b : G} (hab : IsConj a b) :
    z.coeff a = z.coeff b := by
  obtain ⟨c, rfl⟩ := isConj_iff.1 hab
  exact ((mem_center_iff_conj z).1 hz c a).symm

variable (k G) in
/-- For a finite group `G`, the center of `k[G]` (Mathlib's `MonoidAlgebra k G`) is linearly
equivalent to the functions on the conjugacy classes of `G`: a central element goes to its
values on the classes; a function `φ` on the classes goes to the central element with
coefficient `φ [x]` at `x`.
Width: any field `k`, not only `ℂ`.
See more: Topological quantum field theories from compact Lie groups, §2, p. 6.
Catalogue: qt-def-group-algebra-4. -/
noncomputable def centerEquivClassFun [Finite G] :
    Subalgebra.center k (MonoidAlgebra k G) ≃ₗ[k] (ConjClasses G → k) where
  toFun z c := (z : MonoidAlgebra k G).coeff c.exists_rep.choose
  invFun φ := ⟨MonoidAlgebra.ofCoeff
      (Finsupp.equivFunOnFinite.symm fun x => φ (ConjClasses.mk x)), by
    rw [mem_center_iff_conj]
    intro g x
    simp only [Finsupp.coe_equivFunOnFinite_symm]
    exact congrArg φ (ConjClasses.mk_eq_mk_iff_isConj.2 (isConj_iff.2 ⟨g, rfl⟩)).symm⟩
  map_add' z w := rfl
  map_smul' r z := rfl
  left_inv z := by
    apply Subtype.ext
    ext x
    simp only [Finsupp.coe_equivFunOnFinite_symm]
    exact coeff_eq_of_isConj z.2
      (ConjClasses.mk_eq_mk_iff_isConj.1 (ConjClasses.mk x).exists_rep.choose_spec)
  right_inv φ := by
    funext c
    simp only [Finsupp.coe_equivFunOnFinite_symm]
    rw [c.exists_rep.choose_spec]

/-- For a finite group `G`, the center of the complex group algebra `ℂ[G]` (Mathlib's
`MonoidAlgebra ℂ G`) has dimension the number of conjugacy classes of `G`, as the passage's
basis of δ-functions on the conjugacy classes says. Mathlib's product is the convolution for
the counting measure. Not claimed: the normalised Haar measure of a finite group scales the
product by `1 / |G|`; that the center's dimension is the same for it is not proved here.
Narrower than the passage: the finite case (dimension zero) alone; compact Lie groups of
positive dimension are not treated here.
See more: Topological quantum field theories from compact Lie groups, §2, p. 6.
Catalogue: qt-def-group-algebra-4. -/
theorem finrank_center_eq_card_conjClasses [Finite G] :
    Module.finrank ℂ (Subalgebra.center ℂ (MonoidAlgebra ℂ G)) = Nat.card (ConjClasses G) := by
  classical
  have : Fintype (ConjClasses G) := Fintype.ofFinite _
  rw [(centerEquivClassFun ℂ G).finrank_eq, Module.finrank_fintype_fun_eq_card,
    Nat.card_eq_fintype_card]

end OrbitSpaceWidening.FurtherChecks
