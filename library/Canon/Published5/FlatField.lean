import Canon.Lemmas.Published5.FlatStrings
import Canon.Published5.FlatField.Basic
import Canon.Published5.OpenStringBimodule

/-!
# Isomorphisms of bimodules from flat fields

## Main definitions

* `Published5.FlatField.toIso`: mutually inverse flat fields give an isomorphism of bimodules.
-/

open CategoryTheory Filter
open scoped Matrix

noncomputable section

namespace Published5.FlatField

open PointedGraph PathSystem VonNeumannAlgebra

variable {K L : PointedGraph} {α β : Connection K L}

theorem whisker_mul_matrix (u : FlatField α β) (x : K.Vertex) (w : L.Vertex) :
    whisker (K.Edge x) u.val w * α.matrix x w = β.matrix x w * amplify L.Edge (u.val x) w := by
  ext ⟨y, k, m'⟩ ⟨z, m, l⟩
  exact (whisker_mul_apply u.val w (α.matrix x w) y k m' ⟨z, m, l⟩).trans
    ((u.flat k m m' l).symm.trans
      (mul_amplify_apply (u.val x) w (β.matrix x w) ⟨y, k, m'⟩ z m l).symm)

/-- Multiplication of open strings by a flat field. -/
def toIntertwiner (u : FlatField α β) : α.paths.intertwiners β.paths :=
  ⟨fun n => whisker (K.Path n) u.val, .of_forall fun _ => whisker_mul_exchange u.whisker_mul_matrix⟩

theorem toIntertwiner_leftMul (u : FlatField α β) (a : K.Strings) :
    comp u.toIntertwiner (α.leftMul a) = comp (β.leftMul a) u.toIntertwiner :=
  Subtype.ext <| funext fun n => funext fun w => (amplify_mul_whisker (a.1 n) u.val w).symm

/-- Multiplication by a flat field is a map of bimodules. -/
def toHom (u : FlatField α β) : α.toBimodule ⟶ β.toBimodule where
  toCLM := toCLM u.toIntertwiner
  comp_left := Connection.comp_eq_comp_of_strings α.left_normal β.left_normal fun a => by
    rw [Connection.left_toCLM, Connection.left_toCLM, ← toCLM_comp, toIntertwiner_leftMul,
      toCLM_comp]
  comp_right := Connection.toCLM_comp_right u.toIntertwiner

theorem toHom_comp {u : FlatField α β} {v : FlatField β α} (h : ∀ x z, v.val x z * u.val x z = 1) :
    u.toHom ≫ v.toHom = 𝟙 α.toBimodule :=
  Bimodule.Hom.ext <| (toCLM_comp _ _).symm.trans <| toCLM_eq_one <| .of_forall fun n =>
    funext fun w => by
      refine (whisker_mul v.val u.val w).symm.trans ?_
      simp only [h]
      exact whisker_one w

/-- Mutually inverse flat fields between two connections give an isomorphism of their bimodules: it
multiplies the vertical edges of open strings by the first field. If the first field is unitary, the
second one is its adjoint, and the isomorphism is unitary.

See more: asaeda-haagerup-exotic-subfactors p.20
See more: asaeda-haagerup-exotic-subfactors p.21 -/
def toIso (u : FlatField α β) (v : FlatField β α) (h : ∀ x z, v.val x z * u.val x z = 1)
    (h' : ∀ x z, u.val x z * v.val x z = 1) : α.toBimodule ≅ β.toBimodule :=
  ⟨u.toHom, v.toHom, toHom_comp h, toHom_comp h'⟩

end Published5.FlatField
