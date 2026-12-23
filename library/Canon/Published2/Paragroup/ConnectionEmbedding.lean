import Canon.Lemmas.Links2.Paragroup.Amplitude

/-!
# The embedding of string algebras given by a connection

A connection from `K` to `L` lets one regard the strings in `K` as strings that begin with a
vertical edge and then run in `L`.  Ocneanu's subfactor of a connection is the completion of this
inclusion.

## Main definitions

* `Published2.Paragroup.BiunitaryConnection.transport`: the embedding on strings of one length.
* `Published2.Paragroup.BiunitaryConnection.embedding`: the embedding of string algebras.
-/

open Matrix
open scoped Kronecker

namespace Published2.Paragroup.BiunitaryConnection

variable {V W : Type} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
  {K : StringGraph V} {L : WeightedGraph W} (α : BiunitaryConnection K.toWeightedGraph L)

/-- The embedding of the strings of length `n` in `K` in those that begin with a vertical edge and
then run in `L`. Both paths of a string are prolonged by the same vertical edge, in all possible
ways, and then the amplitudes of the connection move that edge to the beginning.

See more: asaeda-haagerup-exotic-subfactors p.15 -/
noncomputable def transport (n : ℕ) : K.Level n →⋆ₐ[ℂ] α.large.Level n where
  toFun x d := α.amp n d *
    (blockDiagonal' fun b => x b ⊗ₖ (1 : Matrix (α.Edge b d) (α.Edge b d) ℂ)) * (α.amp n d)ᴴ
  map_one' := funext fun d => map_one (α.conjExtend n d)
  map_mul' x y := funext fun d => map_mul (α.conjExtend n d) x y
  map_zero' := funext fun d => map_zero (α.conjExtend n d)
  map_add' x y := funext fun d => map_add (α.conjExtend n d) x y
  commutes' r := funext fun d => (α.conjExtend n d).commutes r
  map_star' x := funext fun d => map_star (α.conjExtend n d) x

theorem transport_incl (n : ℕ) (x : K.Level n) :
    α.transport (n + 1) (K.incl n x) = α.large.incl n (α.transport n x) :=
  funext fun d => α.amp_mul_extend_incl x d

theorem transport_inclOfLE {m n : ℕ} (h : m ≤ n) (x : K.Level m) :
    α.transport n (K.inclOfLE h x) = α.large.inclOfLE h (α.transport m x) := by
  induction h with
  | refl => rw [K.inclOfLE_self, α.large.inclOfLE_self]; rfl
  | step h ih =>
    rw [K.inclOfLE_succ h, α.large.inclOfLE_succ h, StarAlgHom.comp_apply, StarAlgHom.comp_apply,
      transport_incl, ih]

/-- The embedding of the string algebra of `K` in the large string algebra of a connection from `K`
to `L`.

See more: asaeda-haagerup-exotic-subfactors p.15 -/
noncomputable def embedding : K.Alg →⋆ₐ[ℂ] α.largeAlg where
  __ := DirectLimit.Algebra.lift K.Level _ _
    (fun n => ((α.large.ofLevel n).comp (α.transport n)).toAlgHom) fun m n h x =>
      (congrArg (α.large.ofLevel n) (α.transport_inclOfLE h x)).trans
        (DirectLimit.Algebra.of_f ..)
  map_star' x := by
    induction x using DirectLimit.induction with | _ n x
    exact map_star ((α.large.ofLevel n).comp (α.transport n)) x

end Published2.Paragroup.BiunitaryConnection
