import Canon.CategoryTheory.Monoidal.Rigid.RightDual
import Canon.CategoryTheory.Monoidal.Rigid.RightDual.Sanity
import Mathlib.RepresentationTheory.Rep.Basic
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Algebra.GroupWithZero.Units.Fintype
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module

noncomputable section

namespace QT.Witnesses.CategoryTheory.Monoidal.Rigid.RightDual

open _root_.CategoryTheory _root_.CategoryTheory.MonoidalCategory _root_.CategoryTheory.Limits

/-- Model: the discrete monoidal category of the symmetric group `S₃` (non-abelian) is weakly
rigid, with `T* = T⁻¹` and `Hom(S, TU) ≅ Hom(T⁻¹S, U) ≅ Hom(SU⁻¹, T)`. -/
def weakRigidity_discrete_perm_three :
    _root_.CategoryTheory.WeakRigidity (Discrete (Equiv.Perm (Fin 3))) :=
  _root_.CategoryTheory.RightDualSanity.discreteWeakRigidity (Equiv.Perm (Fin 3))

/-- The scalar `u ∈ {±1} ⊆ ℚ`. -/
def sgn (u : ℤˣ) : ℚ := ((u : ℤ) : ℚ)

lemma sgn_mul (u v : ℤˣ) : sgn (u * v) = sgn u * sgn v := by
  simp [sgn]

lemma sgn_mul_self (u : ℤˣ) : sgn u * sgn u = 1 := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> norm_num [sgn]

lemma sgn_ne (u v : ℤˣ) (h : u ≠ v) : sgn u - sgn v ≠ 0 := by
  rcases Int.units_eq_one_or u with rfl | rfl <;>
    rcases Int.units_eq_one_or v with rfl | rfl <;>
      first | exact absurd rfl h | norm_num [sgn]

lemma sgn_mul_of_ne (u v : ℤˣ) (h : u ≠ v) : sgn u * sgn v = -1 := by
  rcases Int.units_eq_one_or u with rfl | rfl <;>
    rcases Int.units_eq_one_or v with rfl | rfl <;>
      first | exact absurd rfl h | norm_num [sgn]

/-- The full subcategory of representations on which `-1` acts by the scalar `u`. -/
def comp (u : ℤˣ) : ObjectProperty (Rep ℚ ℤˣ) :=
  fun X => ∀ x : X.V, X.ρ (-1) x = sgn u • x

lemma rho_neg_one_sq (X : Rep ℚ ℤˣ) (x : X.V) : X.ρ (-1) (X.ρ (-1) x) = x := by
  rw [← LinearMap.comp_apply, ← Rep.ρ_mul]
  simp

lemma rho_comm (X : Rep ℚ ℤˣ) (g : ℤˣ) (x : X.V) :
    X.ρ (-1) (X.ρ g x) = X.ρ g (X.ρ (-1) x) := by
  rw [← LinearMap.comp_apply, ← Rep.ρ_mul, mul_comm, Rep.ρ_mul, LinearMap.comp_apply]

/-- The `u`-eigenspace of `-1`. -/
def eig (X : Rep ℚ ℤˣ) (u : ℤˣ) : Submodule ℚ X.V where
  carrier := {x | X.ρ (-1) x = sgn u • x}
  add_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq] at ha hb ⊢
    rw [map_add, ha, hb, smul_add]
  zero_mem' := by simp
  smul_mem' c x hx := by
    simp only [Set.mem_ofPred_eq] at hx ⊢
    rw [map_smul, hx, smul_comm]

lemma eig_le_comap (X : Rep ℚ ℤˣ) (u : ℤˣ) (g : ℤˣ) : eig X u ≤ (eig X u).comap (X.ρ g) :=
  fun x (hx : X.ρ (-1) x = sgn u • x) => by
    show X.ρ (-1) (X.ρ g x) = sgn u • X.ρ g x
    rw [rho_comm, hx, map_smul]

/-- The `u`-isotypic summand of `X`, as a subrepresentation. -/
abbrev summand (X : Rep ℚ ℤˣ) (u : ℤˣ) : Rep ℚ ℤˣ :=
  X.subrepresentation (eig X u) (eig_le_comap X u)

lemma summand_mem (X : Rep ℚ ℤˣ) (u : ℤˣ) : comp u (summand X u) :=
  fun y => Subtype.ext y.2

/-- The projection `x ↦ (x + u·(-1)x)/2`, as a linear map. -/
def projLin (X : Rep ℚ ℤˣ) (u : ℤˣ) : X.V →ₗ[ℚ] X.V :=
  (1 / 2 : ℚ) • (LinearMap.id + sgn u • X.ρ (-1))

lemma projLin_apply (X : Rep ℚ ℤˣ) (u : ℤˣ) (x : X.V) :
    projLin X u x = (1 / 2 : ℚ) • (x + sgn u • X.ρ (-1) x) := rfl

lemma projLin_mem (X : Rep ℚ ℤˣ) (u : ℤˣ) (x : X.V) : projLin X u x ∈ eig X u := by
  show X.ρ (-1) (projLin X u x) = sgn u • projLin X u x
  have key : (sgn u * sgn u) • X.ρ (-1) x = X.ρ (-1) x := by rw [sgn_mul_self, one_smul]
  rw [projLin_apply, map_smul, map_add, map_smul, rho_neg_one_sq]
  linear_combination (norm := module) (-(1 / 2 : ℚ)) • key

/-- The projection of `X` onto its `u`-isotypic summand. -/
def proj (X : Rep ℚ ℤˣ) (u : ℤˣ) : X ⟶ summand X u :=
  Rep.ofHom
    { toLinearMap := LinearMap.codRestrict (eig X u) (projLin X u) (projLin_mem X u)
      isIntertwining' := fun g => by
        ext x
        show projLin X u (X.ρ g x) = X.ρ g (projLin X u x)
        rw [projLin_apply, projLin_apply, map_smul, map_add, map_smul, rho_comm] }

lemma proj_hom_apply (X : Rep ℚ ℤˣ) (u : ℤˣ) (x : X.V) :
    ((proj X u).hom x : X.V) = (1 / 2 : ℚ) • (x + sgn u • X.ρ (-1) x) := rfl

lemma comp_hom_eq_zero {u v : ℤˣ} (huv : u ≠ v) {X Y : Rep ℚ ℤˣ} (hX : comp u X)
    (hY : comp v Y) (f : X ⟶ Y) : f = 0 := by
  ext x
  have h := Rep.hom_comm_apply f (-1) x
  rw [hX, hY, map_smul] at h
  have h' : (sgn u - sgn v) • f.hom x = 0 := by rw [sub_smul, h, sub_self]
  exact (smul_eq_zero.1 h').resolve_left (sgn_ne u v huv)

/-- `Rep ℚ ℤˣ` is abelian, hence has finite biproducts. -/
instance : HasFiniteBiproducts (Rep ℚ ℤˣ) := Abelian.hasFiniteBiproducts

/-- `X` is the biproduct of its two isotypic summands. -/
def isoBiproduct (X : Rep ℚ ℤˣ) :
    X ≅ ⨁ (fun i : (Finset.univ : Finset ℤˣ) => summand X i) where
  hom := biproduct.lift fun i => proj X i
  inv := biproduct.desc fun i => Rep.subtype X (eig X i) (eig_le_comap X i)
  hom_inv_id := by
    rw [biproduct.lift_desc, Finset.sum_coe_sort Finset.univ
        (fun u => proj X u ≫ Rep.subtype X (eig X u) (eig_le_comap X u)),
      show (Finset.univ : Finset ℤˣ) = {1, -1} from by decide, Finset.sum_pair (by decide)]
    ext x
    show projLin X 1 x + projLin X (-1) x = x
    simp only [projLin_apply, sgn, Units.val_one, Units.val_neg, Int.cast_one, Int.cast_neg]
    module
  inv_hom_id := by
    refine biproduct.hom_ext' _ _ fun j => biproduct.hom_ext _ _ fun i => ?_
    rw [biproduct.ι_desc_assoc, Category.assoc, biproduct.lift_π, Category.comp_id]
    by_cases h : j = i
    · subst h
      rw [biproduct.ι_π_self]
      ext y
      have hy : X.ρ (-1) (y : X.V) = sgn j • (y : X.V) := y.2
      show projLin X j (y : X.V) = y
      rw [projLin_apply, hy, smul_smul, sgn_mul_self, one_smul]
      module
    · rw [biproduct.ι_π_ne _ h]
      exact comp_hom_eq_zero (fun h' => h (Subtype.ext h')) (summand_mem X j)
        (summand_mem X i) _

/-- Model: `Rep ℚ ℤˣ`, the rational representations of `{±1}`, graded by the character group
`{±1}` (EGNO §4.14: `Rep(G)` is graded by the characters of the centre `Z(G) = G`): `C_u` is
the full subcategory on which `-1` acts by `u`; every representation is the biproduct of its
two eigenspaces, and `-1` acts on `X ⊗ Y` by `uv` when it acts by `u` on `X` and `v` on `Y`. The
grading is faithful (`groupGrading_rep_units_faithful`). -/
def groupGrading_rep_units : MonoidalCategory.GroupGrading ℤˣ (Rep ℚ ℤˣ) where
  component := comp
  isClosedUnderIsomorphisms u := ⟨fun {X Y} e hX y => by
    rw [← Rep.hom_inv_apply (e := e) (x := y), ← Rep.hom_comm_apply, hX, map_smul]⟩
  containsZero _ := ⟨⟨Rep.trivial ℚ ℤˣ PUnit, (Rep.isZero_iff ℚ ℤˣ _).2 inferInstance,
    fun _ => Subsingleton.elim _ _⟩⟩
  hom_eq_zero hgh _ _ hX hY f := comp_hom_eq_zero hgh hX hY f
  exists_iso_biproduct X :=
    ⟨Finset.univ, fun i => summand X i, fun i => summand_mem X i, ⟨isoBiproduct X⟩⟩
  tensor_mem {g h X Y} hX hY t := by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul x y =>
      show TensorProduct.map (X.ρ (-1)) (Y.ρ (-1)) (x ⊗ₜ y) = _
      rw [TensorProduct.map_tmul, hX, hY, TensorProduct.smul_tmul_smul, sgn_mul]
    | add a b ha hb => rw [map_add, ha, hb, smul_add]

/-- The character `g ↦ g^e` of `{±1}` on `ℚ` (`e = 0` trivial, `e = 1` sign). -/
def charRep (e : ℕ) : Representation ℚ ℤˣ ℚ where
  toFun g := (sgn g ^ e) • LinearMap.id
  map_one' := by ext; simp [sgn]
  map_mul' g h := by ext; simp [sgn_mul, mul_pow, mul_comm]

/-- The grading `groupGrading_rep_units` is faithful: each `C_u` contains a nonzero object
(the trivial representation for `u = 1`, the sign representation for `u = -1`). -/
theorem groupGrading_rep_units_faithful (u : ℤˣ) :
    ∃ X : Rep ℚ ℤˣ, ¬ IsZero X ∧ groupGrading_rep_units.component u X := by
  refine ⟨Rep.of (charRep (if u = 1 then 0 else 1)), fun h => ?_, fun x => ?_⟩
  · have := (Rep.isZero_iff ℚ ℤˣ _).1 h
    exact zero_ne_one (Subsingleton.elim (0 : ℚ) 1)
  · show (sgn (-1) ^ (if u = 1 then 0 else 1)) • x = sgn u • x
    rcases Int.units_eq_one_or u with rfl | rfl <;> simp [sgn]

end QT.Witnesses.CategoryTheory.Monoidal.Rigid.RightDual

