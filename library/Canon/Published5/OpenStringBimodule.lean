import Canon.Lemmas.Published5.LeftAction

/-!
# The bimodule of open strings of a connection

## Main definitions

* `Published5.Connection.toBimodule`: the bimodule of a connection.
-/

noncomputable section

namespace Published5.Connection

open PointedGraph PathSystem VonNeumannAlgebra

variable {K L : PointedGraph} (α : Connection K L)

/-- The left action of the string algebra of the upper graph: the only normal one that extends that
of the strings. -/
def left : K.stringAlgebra.toStarSubalgebra →⋆ₐ[ℂ] (α.paths.Space →L[ℂ] α.paths.Space) :=
  Classical.choose α.existsUnique_left_action

theorem left_normal : IsNormalMap fun k => α.left k :=
  (Classical.choose_spec α.existsUnique_left_action).1.1

theorem left_toCLM (a : K.Strings) : α.left ⟨toCLM a, toCLM_mem a⟩ = toCLM (α.leftMul a) :=
  (Classical.choose_spec α.existsUnique_left_action).1.2 a

/-- The right action of the string algebra of the lower graph: the only normal one that extends that
of the strings. -/
def right : L.stringAlgebra.toStarSubalgebra →⋆ₐ[ℂ] (α.paths.Space →L[ℂ] α.paths.Space)ᵐᵒᵖ :=
  Classical.choose α.existsUnique_right_action

theorem right_normal : IsNormalMap fun y => (α.right y).unop :=
  (Classical.choose_spec α.existsUnique_right_action).1.1

variable {α}

theorem right_comp_toCLM (y : L.stringAlgebra.toStarSubalgebra) (x : L.paths.intertwiners α.paths) :
    (α.right y).unop ∘L toCLM x = toCLM x ∘L (L.standardForm.right y).unop := by
  obtain ⟨f, hf, h⟩ := exists_right_extension α.exists_nonempty_path
  rw [right_action_ext α.right_normal hf fun b => MulOpposite.unop_injective <| ext_vector fun x =>
    ((Classical.choose_spec α.existsUnique_right_action).1.2 b x).trans
      (right_extension_vector h b x).symm]
  exact h y x

theorem right_vector (y : L.stringAlgebra.toStarSubalgebra) (x : L.paths.intertwiners α.paths) :
    (α.right y).unop (vector x) = toCLM x (y.1 L.vacuum) := by
  rw [← toCLM_vacuum, ← rightMul_vacuum]
  exact DFunLike.congr_fun (right_comp_toCLM y x) L.vacuum

theorem toCLM_comp_right {K' : PointedGraph} {β : Connection K' L}
    (T : α.paths.intertwiners β.paths) (y : L.stringAlgebra.toStarSubalgebra) :
    toCLM T ∘L (α.right y).unop = (β.right y).unop ∘L toCLM T :=
  ext_vector fun x => by
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, right_vector, toCLM_vector,
      right_vector, toCLM_comp, ContinuousLinearMap.comp_apply]

variable (α) in
/-- The bimodule of a connection: the Hilbert space of its open strings, on which the strings of the
upper graph act from the left and the strings of the lower graph from the right. This determines the
actions of the string algebras, since the strings are weakly dense.

See more: asaeda-haagerup-exotic-subfactors p.16 -/
def toBimodule : Bimodule K.stringAlgebra L.stringAlgebra where
  space := α.paths.Space
  left := α.left
  right := α.right
  left_normal := α.left_normal
  right_normal := α.right_normal
  left_right_comm k y := (comp_eq_comp_of_strings α.left_normal α.left_normal
    (T := (α.right y).unop) (fun a => by rw [left_toCLM, toCLM_comp_right]) k).symm

end Published5.Connection
