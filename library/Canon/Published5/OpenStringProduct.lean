import Canon.Lemmas.Published5.ExchangeProduct

/-!
# Products of open strings

## Main definitions

* `Published5.Connection.mulOpen`: the product of open strings of two connections.
* `Published5.Connection.unitOpen`: the strings as open strings of the trivial connection.
-/

open scoped Matrix

noncomputable section

namespace Published5.Connection

open PathSystem

variable {K L M : PointedGraph} {α : Connection K L}

/-- The product `x · y` of an open string `x` of a connection with the open strings `y` of a second
connection, as a map of `y`: if the lower path of `x` is the upper part of `y`, it is replaced by
the upper path of `x`, with the vertical edge of `x` before that of `y`. -/
def mulOpen (β : Connection L M) (x : L.paths.intertwiners α.paths) :
    β.paths.intertwiners (α.prod β).paths :=
  ⟨fun n u => (amplify β.Edge (x.1 n) u).submatrix prolongAssoc.symm id, x.2.mono fun n h u => by
    have h1 : x.1 (n + 1) = fun w => α.paths.rewrite n w * amplify L.Edge (x.1 n) w :=
      funext fun w => (Matrix.mul_one _).symm.trans (h w)
    simp only [h1]
    exact mulOpen_step α β (x.1 n) u⟩

variable (K) in
/-- The strings as open strings of the trivial connection. -/
def unitOpen : K.paths.intertwiners (one K).paths :=
  ⟨fun n w => (1 : Matrix (K.Path n w) (K.Path n w) ℂ).submatrix (prolongRefl (K.Path n) w) id,
    .of_forall fun n w => by
      have h1 : (one K).matrix = fun v w => (1 : Matrix (K.Edge v w) (K.Edge v w) ℂ).submatrix
        (prolongRefl (K.Edge v) w) (reflProlong K.Edge v w) :=
          funext fun v => funext fun w => cellMatrix_one v w
      refine (Matrix.mul_one _).trans ((exchange_refl_mul w).symm.trans ?_)
      rw [← h1]
      rfl⟩

end Published5.Connection
