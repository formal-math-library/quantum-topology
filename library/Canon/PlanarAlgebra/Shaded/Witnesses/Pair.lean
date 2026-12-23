/-
Two copies of the scalar planar algebra.
-/
import Canon.PlanarAlgebra.Shaded.Witnesses.Scalar

/-!
# The sum of two scalar planar algebras

Tangles multiply coordinatewise in `ℂ × ℂ`, written as functions on two points. It is a planar
∗-algebra with two-dimensional spaces without marked points.
-/

namespace ShadedPlanar

/-- Coordinatewise multiplication on pairs. -/
noncomputable def pairOperations : Operations fun _ : Colour => Fin 2 → ℂ where
  act T x j := scalarOperations.act T fun i => x i j
  star f j := scalarOperations.star (c := ((false, 0) : Colour)) (f j)

theorem pairOperations_isPlanarStarAlgebra : IsPlanarStarAlgebra pairOperations where
  multilinear {ι} {X} {Y} T := by
    obtain ⟨f, hf⟩ := scalarOperations_multilinear T
    exact ⟨MultilinearMap.pi fun j => f.compLinearMap fun _ => LinearMap.proj j,
      fun x => funext fun j => hf fun i => x i j⟩
  isotopic h x := funext fun j => scalarOperations_act_isotopic h fun i => x i j
  act_one {c} x := funext fun j =>
    scalarOperations_isPlanarStarAlgebra.act_one (c := c) fun i => x i j
  act_relabel T e x := funext fun j =>
    scalarOperations_isPlanarStarAlgebra.act_relabel T e fun i => x i j
  act_glue T S x := funext fun j =>
    scalarOperations_isPlanarStarAlgebra.act_glue T S fun q => x q j
  star_star x := funext fun j => Complex.conj_conj (x j)
  star_add x y := funext fun j => map_add _ (x j) (y j)
  star_smul a x := funext fun j => map_mul _ a (x j)
  act_mirror T x := funext fun j =>
    scalarOperations_isPlanarStarAlgebra.act_mirror T fun i => x i j

theorem pairOperations_mul {s : Bool} {n : ℕ} (x y : Fin 2 → ℂ) :
    pairOperations.mul (s := s) (n := n) x y = x * y :=
  funext fun j => by
    show ((discs (Slice.disc 0 false :: Slice.disc (2 * n) true :: maxes n n)).map
      fun b => (bif b then y else x) j).prod = x j * y j
    simp [discs_cons, discs_maxes, Slice.name?]

theorem pairOperations_incl {s : Bool} {n : ℕ} (x : Fin 2 → ℂ) :
    pairOperations.incl (s := s) (n := n) x = x :=
  funext fun j => by
    show ((discs [Slice.disc 0 (), Slice.min n]).map fun _ => x j).prod = x j
    simp [discs_cons, discs_nil, Slice.name?]

end ShadedPlanar
