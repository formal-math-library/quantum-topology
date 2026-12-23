import Canon.RingTheory.HopfAlgebra.Weak.Basic

universe u v

namespace WeakHopfAlgebra

section GroupLike
variable (R : Type u) {A : Type v} [CommSemiring R] [Semiring A] [WeakHopfAlgebra R A]

/-- The printed group-like elements (an invertible `g ∈ A` with `Δ(g) = (g ⊗ g)Δ(1) = Δ(1)(g ⊗ g)`)
against the definition `groupLike R A`, which encodes them as a subgroup of the unit group `Aˣ`
over a commutative-semiring base `R`: a unit `u` lies in `groupLike R A` exactly when its value
`(u : A)` satisfies the printed predicate `IsGroupLike R`.
See more: eno-fusion-categories, §4.2, prose (p. 16). -/
theorem mem_groupLike_iff (u : Aˣ) : u ∈ groupLike R A ↔ IsGroupLike R (u : A) :=
  ⟨fun h => ⟨u.isUnit, h.1, h.2⟩, fun h => ⟨h.2.1, h.2.2⟩⟩

/-- The printed group-like elements against the encoding in `Aˣ` (`groupLike R A`, base a
commutative semiring `R`), the other way: every `g ∈ A` that is group-like as printed
(`IsGroupLike R g`) is the value of exactly one unit `u ∈ groupLike R A`.
See more: eno-fusion-categories, §4.2, prose (p. 16). -/
theorem existsUnique_mem_groupLike_of_isGroupLike {g : A} (hg : IsGroupLike R g) :
    ∃! u : Aˣ, u ∈ groupLike R A ∧ (u : A) = g :=
  ⟨hg.1.unit, ⟨(mem_groupLike_iff R hg.1.unit).2 (by rw [IsUnit.unit_spec]; exact hg),
    IsUnit.unit_spec hg.1⟩, fun v hv => Units.ext (hv.2.trans (IsUnit.unit_spec hg.1).symm)⟩

/-- The printed group-like elements against the encoding in `Aˣ` (`groupLike R A`, base a
commutative semiring `R`): for `g ∈ A` group-like as printed (`IsGroupLike R g`), the unit
`hg.1.unit` that its invertibility gives lies in `groupLike R A` and has value `g`.
See more: eno-fusion-categories, §4.2, prose (p. 16). -/
theorem isUnit_unit_mem_groupLike {g : A} (hg : IsGroupLike R g) :
    hg.1.unit ∈ groupLike R A ∧ ((hg.1.unit : Aˣ) : A) = g :=
  ⟨(mem_groupLike_iff R hg.1.unit).2 (by rw [IsUnit.unit_spec]; exact hg), IsUnit.unit_spec hg.1⟩

/-- The printed set of group-like elements of `A` against the image in `A` of the encoding
`groupLike R A ≤ Aˣ` (base a commutative semiring `R`): `g ∈ A` is group-like as printed
(`IsGroupLike R g`) exactly when it is the value of some unit in `groupLike R A`.
See more: eno-fusion-categories, §4.2, prose (p. 16). -/
theorem isGroupLike_iff_exists_mem_groupLike (g : A) :
    IsGroupLike R g ↔ ∃ u ∈ groupLike R A, (u : A) = g :=
  ⟨fun hg => ⟨hg.1.unit, isUnit_unit_mem_groupLike R hg⟩,
    fun ⟨u, hu, hug⟩ => hug ▸ (mem_groupLike_iff R u).1 hu⟩

end GroupLike

end WeakHopfAlgebra
