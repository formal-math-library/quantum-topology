/-
The point as an object of the higher bordism categories.
-/
import Canon.Bordism.Higher.Gamma
import Canon.Lemmas.Bordism.Higher.Box

/-!
# The point as an object of bordisms

In the model of Calaque and Scheimbauer the objects of the `n`-fold simplicial space of bordisms are
`n`-dimensional submanifolds of `ℝ^∞ × ℝ^n` over an open box of `ℝ^n`.  So the manifold with one
point appears as such an open box.

## Main definition

* `Published3.pointObject n`: the point, an object of the `Γ`-object of `n`-dimensional bordisms.
-/

open HigherBord HigherCat

namespace Published3

/-- The **point** as an object of the `n`-dimensional bordisms cut along `n` directions: the open
unit cube `(0, 1)^n`, the whole box spanned by the interval from `0` to `1` in each direction.  The
cube is the manifold with one point, thickened by its `n` normal directions.

See more: lurie-classification-tft-cobordism-hypothesis p.23
See more: calaque-scheimbauer-infinity-n-cobordisms p.70
Convention: the point of Bord_n (p.23) in the model of p.70, which has n = 2 and a framing, left out here; the cube lies in ℝ^0 × ℝ^n, so over the origin of ℝ^∞, and is a vertex of the level (0, …, 0) of the value at ⟨1⟩ of the Γ-object of bordisms. -/
def pointObject (n : ℕ) : NUpleSimplicialSpace.Obj ((PBordGamma n n).obj (1 : ℕ)) :=
  ⟨(fun _ => IntSimplex.unitFamily 0 0,
      fun _ => Total.toInf '' (PBordSimplex.box fun _ : Fin n => IntSimplex.unitFamily 0 0).M),
    ⟨0, fun _ => ⟨_, rfl, rfl⟩⟩, Subsingleton.pairwise⟩

end Published3
