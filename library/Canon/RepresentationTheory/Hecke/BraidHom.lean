import Canon.Lemmas.Coxeter.HeckeBraid

/-!
# The canonical homomorphism from the braid group to the Hecke algebra

For a Coxeter system `(W, S)` the standard generators `h_s` of the Hecke algebra `H(W)` are
invertible and satisfy the braid relations of `(W, S)`. The generators `σ_s` of the braid group
`B_W` can therefore be sent to them, which gives a group homomorphism from `B_W` into the units
of `H(W)`.
-/

namespace CoxeterSystem

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

/-- The canonical homomorphism `B_W → H(W)` of a Coxeter system `(W, S)`: the homomorphism of
groups from the braid group `B_W` to the units of the Hecke algebra `H(W)` whose value at each
generator `σ_s` is the standard generator `h_s`.

Here `S` is indexed by `B`; the braid group `B_W` is `M.BraidGroup`, presented by the generators
`M.braidGenerator s` and the braid relations of the Coxeter matrix `M`; and `h_s` is
`cs.heckeUnit s`, a unit of `cs.heckeAlgebra`. No hypothesis is taken: the braid relations among
the `h_s`, which make the map well defined, are proved beneath
(`CoxeterSystem.freeGroupLift_heckeUnit_eq_one`).

The homomorphism does not factor through `W`: the square of `σ_s` is not sent to `1`.

See more: libedinsky-gentle-intro-soergel p.20 -/
noncomputable def braidHeckeHom : M.BraidGroup →* cs.heckeAlgebraˣ :=
  PresentedGroup.toGroup (f := cs.heckeUnit) fun _ hr => cs.freeGroupLift_heckeUnit_eq_one hr

end CoxeterSystem
