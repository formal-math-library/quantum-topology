import Canon.RepresentationTheory.Hecke.Cells
import Canon.RepresentationTheory.Hecke.Quasisplit

noncomputable section

open LaurentPolynomial

namespace CoxeterSystem

variable {B W H : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
  [Ring H] [Algebra ℤ[T;T⁻¹] H] (c : Module.Basis W ℤ[T;T⁻¹] H)

/-- The set `c!` of `ι`-stable two-sided cells: the two-sided cells `Γ` of `W` (for the basis `c`)
with `ι(Γ) = Γ` as sets. In the source `W` is `W̃`, `c` its Kazhdan–Lusztig basis and `ι` the
diagram automorphism of §16.2, and the set is written `c!_{W̃}`.
See more: Lusztig, *Hecke algebras with unequal parameters*, §23.4, unnumbered, p. 117.
Catalogue: rt-con-map-f-two-sided-cells-w-stable-two-sided-cells-w-tilde-meeti. -/
def klTwoSidedCellsStable (ι : MulAut W) : Set (Set W) :=
  {Γ | Γ ∈ cs.klTwoSidedCells c ∧ ι '' Γ = Γ}

/-- The set `c*` of two-sided cells meeting the fixed subgroup: the two-sided cells `Γ` of `W`
(for the basis `c`) containing some `w` with `ι(w) = w`. In the source the set is written
`c*_{W̃}`, the two-sided cells of `W̃` meeting `W = W̃^ι`.
See more: Lusztig, *Hecke algebras with unequal parameters*, §23.4, unnumbered, p. 117.
Catalogue: rt-con-map-f-two-sided-cells-w-stable-two-sided-cells-w-tilde-meeti. -/
def klTwoSidedCellsMeetingFixed (ι : MulAut W) : Set (Set W) :=
  {Γ | Γ ∈ cs.klTwoSidedCells c ∧ ∃ w ∈ Γ, w ∈ fixedSubgroup ι}

end CoxeterSystem

namespace CoxeterSystem.QuasisplitData

variable {B W H H' : Type*} [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}
  {L : W → ℕ} (Q : cs.QuasisplitData L)
  [Ring H] [Algebra ℤ[T;T⁻¹] H] (c : Module.Basis W ℤ[T;T⁻¹] H)
  [Ring H'] [Algebra ℤ[T;T⁻¹] H'] (c' : Module.Basis Q.Wtilde ℤ[T;T⁻¹] H')

/-- Lusztig's map `f : c_W → c*_{W̃}`: a two-sided cell `Γ` of `W` (for the basis `c`) goes to the
two-sided cell of `W̃` (for the basis `c'`) containing `e(Γ)`, `e : W ≃ W̃^ι`; concretely the
two-sided cell of `e(w)` for a chosen `w` with `Γ` the two-sided cell of `w`. The representative
is `Γ.2.choose`; that the value does not depend on it is §16.20(b).
See more: Lusztig, *Hecke algebras with unequal parameters*, §23.4, unnumbered, p. 117.
Catalogue: rt-con-map-f-two-sided-cells-w-stable-two-sided-cells-w-tilde-meeti. -/
def twoSidedCellMap (Γ : cs.klTwoSidedCells c) : Q.cstilde.klTwoSidedCells c' :=
  ⟨Q.cstilde.klTwoSidedCell c' (Q.equiv Γ.2.choose), Set.mem_range_self _⟩

end CoxeterSystem.QuasisplitData
