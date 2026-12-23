import Canon.Topology.Knot.Khovanov.Cube
import Mathlib.CategoryTheory.Abelian.Basic
import Mathlib.CategoryTheory.Preadditive.Mat
import Mathlib.CategoryTheory.Preadditive.SingleObj

noncomputable section

namespace CubeNonAbelianProbe

open CategoryTheory Limits

/-- The category of integer matrices (`Mat_` over `ℤ` as a one-object category) carries no abelian
structure. -/
theorem isEmpty_abelian_mat_int : IsEmpty (Abelian (Mat_ (SingleObj ℤᵐᵒᵖ))) := by
  refine ⟨fun A => ?_⟩
  have bal : ∀ (C : Type 1) [Category.{0} C] [Abelian C] {X Y : C} (f : X ⟶ Y) [Mono f] [Epi f],
      IsIso f := fun _ _ _ _ _ f _ _ => isIso_of_mono_of_epi f
  let X : Mat_ (SingleObj ℤᵐᵒᵖ) := Mat_.mk Unit fun _ => SingleObj.star ℤᵐᵒᵖ
  obtain ⟨f, hf⟩ : ∃ f : X ⟶ X, ∀ i j, f i j = MulOpposite.op (2 : ℤ) :=
    ⟨fun _ _ => MulOpposite.op (2 : ℤ), fun _ _ => rfl⟩
  have cancel : ∀ u v : ℤᵐᵒᵖ, MulOpposite.op (2 : ℤ) * u = MulOpposite.op 2 * v → u = v := by
    intro u v h
    apply MulOpposite.unop_injective
    have h' := congrArg MulOpposite.unop h
    simp only [MulOpposite.unop_mul, MulOpposite.unop_op] at h'
    omega
  have cancel' : ∀ u v : ℤᵐᵒᵖ, u * MulOpposite.op (2 : ℤ) = v * MulOpposite.op 2 → u = v := by
    intro u v h
    apply MulOpposite.unop_injective
    have h' := congrArg MulOpposite.unop h
    simp only [MulOpposite.unop_mul, MulOpposite.unop_op] at h'
    omega
  have hm : Mono f := ⟨fun {Z} g h e => by
    ext i j
    have e' := congrFun (congrFun e i) j
    simp only [Mat_.comp_apply, Finset.univ_unique, Finset.sum_singleton, hf,
      SingleObj.comp_as_mul] at e'
    exact cancel _ _ e'⟩
  have he : Epi f := ⟨fun {Z} g h e => by
    ext i j
    have e' := congrFun (congrFun e i) j
    simp only [Mat_.comp_apply, Finset.univ_unique, Finset.sum_singleton, hf,
      SingleObj.comp_as_mul] at e'
    exact cancel' _ _ e'⟩
  have hi : IsIso f := @bal _ _ A _ _ f hm he
  have e := congrFun (congrFun (IsIso.hom_inv_id f) ()) ()
  rw [Mat_.comp_apply, Mat_.id_apply_self, Fintype.sum_unique, hf, SingleObj.comp_as_mul,
    SingleObj.id_as_one] at e
  have e' : 2 * MulOpposite.unop ((inv f) () () : ℤᵐᵒᵖ) = 1 := congrArg MulOpposite.unop e
  omega

/-- Outside the abelian regime: over the category of integer matrices, which is not abelian, the
complex `C(V)` of some skew `{0}`-cube has a nonzero
component `V(∅) → V({0})` of `d^0`. -/
theorem exists_skewCube_mat_int_complex_d_zero_ne_zero :
    ∃ V : SkewCube (Fin 1) (Mat_ (SingleObj ℤᵐᵒᵖ)),
      biproduct.ι (fun L : {L : Finset (Fin 1) // (L.card : ℤ) = 0} => V.obj L.1)
          ⟨∅, by simp only [Finset.card_empty, Nat.cast_zero]⟩ ≫
        V.complex.d 0 (0 + 1) ≫
          biproduct.π (fun L : {L : Finset (Fin 1) // (L.card : ℤ) = 0 + 1} => V.obj L.1)
            ⟨{0}, by simp only [Finset.card_singleton, Nat.cast_one, zero_add]⟩ ≠ 0 := by
  let X : Mat_ (SingleObj ℤᵐᵒᵖ) := Mat_.mk Unit fun _ => SingleObj.star ℤᵐᵒᵖ
  obtain ⟨f, hf⟩ : ∃ f : X ⟶ X, ∀ i j, f i j = MulOpposite.op (2 : ℤ) :=
    ⟨fun _ _ => MulOpposite.op (2 : ℤ), fun _ _ => rfl⟩
  refine ⟨{ obj := fun _ => X, map := fun _ _ _ => f, anticomm := fun L a b _ _ hab _ =>
    (hab (by rw [Subsingleton.elim b a]; exact Finset.mem_insert_self a L)).elim }, ?_⟩
  simp only [SkewCube.complex, CochainComplex.of_d, SkewCube.complexD, biproduct.ι_matrix_assoc,
    biproduct.lift_π, Fin.sum_univ_one]
  rw [SkewCube.edge, dif_pos (show (0 : Fin 1) ∉ (∅ : Finset (Fin 1)) ∧
    insert (0 : Fin 1) (∅ : Finset (Fin 1)) = {0} from
      ⟨Finset.notMem_empty 0, by simp only [insert_empty_eq]⟩)]
  simp only [eqToHom_refl, Category.comp_id]
  intro h
  have e := congrFun (congrFun h ()) ()
  rw [hf] at e
  change MulOpposite.op (2 : ℤ) = 0 at e
  rw [MulOpposite.op_eq_zero_iff] at e
  omega

end CubeNonAbelianProbe
