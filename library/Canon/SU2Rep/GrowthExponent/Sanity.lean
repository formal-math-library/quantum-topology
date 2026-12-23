import Canon.SU2Rep.GrowthExponent
import Canon.SU2Rep.Witnesses.Representations
import Canon.Lemmas.SU2Rep.GenericValues
import Canon.Lemmas.SU2Rep.NegIdTorus

/-!
# Tests for the generic maximum of `h¹ - h⁰`

`SU2Rep.halfGenericMax S` is computed on the set of all representations of the groups of the
simplest 3-manifolds, where it agrees with the known growth of the quantum `SU(2)` invariants:
`-3/2` for the trivial group (the 3-sphere, `Z_r = √(2/r) sin(π/r)`), `0` for the infinite cyclic
group (`S¹ × S²`, `Z_r = 1`), `(3n - 3)/2` for the free group on `n` generators (the connected sum
of `n` copies of `S¹ × S²`, `Z_r = Z_r(S³)^(1-n)`), `-3/2` for the group of order two (real
projective 3-space), `-1/2` for the cyclic group of order four (a lens space) and `0` for the
quaternion group of order eight.

For a finitely generated group the definition is shown to work on every non-empty set `S` of
representations: `h¹ - h⁰` is upper semicontinuous for the Zariski topology, every irreducible
component of `S` has exactly one generic value, the smallest value of `h¹ - h⁰` on the component,
and `halfGenericMax S` is half of the largest generic value. On the set of all representations
the components are the irreducible components of the real algebraic set `Hom(Γ, SU(2))`.

A representation `ρ` in `S` bounds `halfGenericMax S` from below by `-h⁰(ρ) / 2`. So the value on
the set of all representations of a finitely generated group is `-3/2`, that of the 3-sphere,
exactly when all representations are central, and it is non-negative for a perfect group with a
non-trivial representation.

Only generic values count. On the free abelian group of rank `n ≥ 1` the only generic value is
`n - 1`, so that the value is `(n - 1) / 2`: it is `1` for the group of the 3-torus, whose
invariant is `r - 1`, although `h¹ - h⁰ = 6` at the trivial representation. The trivial
representation taken as a set by itself has the value `3`.

The same happens for the mapping torus of the diffeomorphism `-Id` of the torus, whose invariant
is again `r - 1`. Its group is `ℤ² ⋊ ℤ` with a generator of `ℤ` acting on `ℤ²` by inversion. The
largest generic value of `h¹ - h⁰` is `2` and the value is `1`, although `h¹ - h⁰ = 4` at the
representation that is trivial on `ℤ²` and sends the generator of `ℤ` to `diag(i, -i)`.

The sets of the source are the sets of flat connections with a given value of the Chern–Simons
functional. For the cyclic group of order four the central representations give `-3/2` and the
others `-1/2`; for two disjoint sets that are relatively open in their union the value on the
union is the larger of the two values.
-/

namespace SU2Rep

namespace HalfGenericMaxSanity

open Matrix Topology IrreducibleSubset

variable {Γ : Type*} [Group Γ]

/-- The set of all representations of a group `Γ` in `SU(2)`. -/
abbrev allReps (Γ : Type*) [Group Γ] : Set (Γ →* specialUnitaryGroup (Fin 2) ℂ) :=
  Set.univ

/-! ### How the value is computed -/

/-- Every generic value of `h¹ - h⁰` on a set `S` is the value of `h¹ - h⁰` at a representation
of `S`. -/
theorem genericValues_subset_image (S : Set (Γ →* specialUnitaryGroup (Fin 2) ℂ)) :
    genericValues S ⊆
      (fun ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ => (h1 ρ : ℤ) - (h0 ρ : ℤ)) '' S :=
  fun _ hc => exists_mem_eq_of_mem_genericValues hc

/-- The generic values on the set of all representations are the generic values of the
irreducible components of the real algebraic set `Hom(Γ, SU(2))`: the integers `c` for which some
irreducible component `C` has a non-empty relatively Zariski-open subset on which
`h¹ - h⁰ = c`. -/
theorem genericValues_univ_eq :
    genericValues (Set.univ : Set (Γ →* specialUnitaryGroup (Fin 2) ℂ)) =
      {c : ℤ | ∃ C ∈ AlgebraicSet.irreducibleComponents (coordinateRing Γ),
        ∃ U : Set (Γ →* specialUnitaryGroup (Fin 2) ℂ),
          IsOpen[AlgebraicSet.zariskiTopology (coordinateRing Γ)] U ∧
            (U ∩ C).Nonempty ∧ ∀ ρ ∈ U ∩ C, (h1 ρ : ℤ) - (h0 ρ : ℤ) = c} :=
  genericValues_univ

/-- If `h¹ - h⁰` takes its largest value `c` on a whole non-empty Zariski-open subset of
`Hom(Γ, SU(2))`, then `c` is the largest generic value on the set of all representations. -/
theorem isGreatest_genericValues_of_isOpen {U : Set (Γ →* specialUnitaryGroup (Fin 2) ℂ)}
    (hU : IsOpen[AlgebraicSet.zariskiTopology (coordinateRing Γ)] U) (hne : U.Nonempty) {c : ℤ}
    (hc : ∀ ρ ∈ U, (h1 ρ : ℤ) - (h0 ρ : ℤ) = c)
    (hle : ∀ ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ, (h1 ρ : ℤ) - (h0 ρ : ℤ) ≤ c) :
    IsGreatest (genericValues (Set.univ : Set (Γ →* specialUnitaryGroup (Fin 2) ℂ))) c := by
  rw [genericValues_univ]
  exact isGreatest_generic_of_isOpen hU hne hc hle

/-- If `h¹ - h⁰` takes its largest value `c` on a whole non-empty Zariski-open subset of
`Hom(Γ, SU(2))`, then the value on the set of all representations is `c / 2`. -/
theorem halfGenericMax_univ_eq_of_isOpen {U : Set (Γ →* specialUnitaryGroup (Fin 2) ℂ)}
    (hU : IsOpen[AlgebraicSet.zariskiTopology (coordinateRing Γ)] U) (hne : U.Nonempty) {c : ℤ}
    (hc : ∀ ρ ∈ U, (h1 ρ : ℤ) - (h0 ρ : ℤ) = c)
    (hle : ∀ ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ, (h1 ρ : ℤ) - (h0 ρ : ℤ) ≤ c) :
    halfGenericMax (Set.univ : Set (Γ →* specialUnitaryGroup (Fin 2) ℂ)) = (c : ℝ) / 2 :=
  halfGenericMax_eq_of_isGreatest (isGreatest_genericValues_of_isOpen hU hne hc hle)

/-- If `h¹ - h⁰` has the same value `c` at all representations of a non-empty set `S`, then `c`
is the only generic value on `S`. -/
theorem genericValues_eq_singleton {S : Set (Γ →* specialUnitaryGroup (Fin 2) ℂ)}
    (hS : S.Nonempty) {c : ℤ} (hc : ∀ ρ ∈ S, (h1 ρ : ℤ) - (h0 ρ : ℤ) = c) :
    genericValues S = {c} :=
  genericValues_eq_singleton_of_forall hS hc

/-- If `h¹ - h⁰` has the same value `c` at all representations of a non-empty set `S`, the value
on `S` is `c / 2`. -/
theorem halfGenericMax_eq_of_forall {S : Set (Γ →* specialUnitaryGroup (Fin 2) ℂ)}
    (hS : S.Nonempty) {c : ℤ} (hc : ∀ ρ ∈ S, (h1 ρ : ℤ) - (h0 ρ : ℤ) = c) :
    halfGenericMax S = (c : ℝ) / 2 := by
  rw [halfGenericMax, genericValues_eq_singleton hS hc, Set.image_singleton, csSup_singleton]

/-- If `h¹ - h⁰` has the same value `c` at all representations of `Γ`, the value on the set of
all representations is `c / 2`. -/
theorem halfGenericMax_univ_eq_of_forall {c : ℤ}
    (hc : ∀ ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ, (h1 ρ : ℤ) - (h0 ρ : ℤ) = c) :
    halfGenericMax (Set.univ : Set (Γ →* specialUnitaryGroup (Fin 2) ℂ)) = (c : ℝ) / 2 :=
  halfGenericMax_eq_of_forall Set.univ_nonempty fun ρ _ => hc ρ

/-- A set with the single representation `ρ` has the value `(h¹(ρ) - h⁰(ρ)) / 2`. -/
theorem halfGenericMax_singleton (ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ) :
    halfGenericMax {ρ} = ((h1 ρ : ℝ) - (h0 ρ : ℝ)) / 2 := by
  rw [halfGenericMax_eq_of_forall (Set.singleton_nonempty ρ) (c := (h1 ρ : ℤ) - (h0 ρ : ℤ))
    fun σ hσ => by rw [Set.mem_singleton_iff.mp hσ]]
  push_cast
  rfl

/-- On the empty set there is no generic value, and the value is the default `0`. -/
theorem halfGenericMax_empty :
    halfGenericMax (∅ : Set (Γ →* specialUnitaryGroup (Fin 2) ℂ)) = 0 := by
  have h : genericValues (∅ : Set (Γ →* specialUnitaryGroup (Fin 2) ℂ)) = ∅ := by
    apply Set.eq_empty_of_forall_notMem
    intro c hc
    obtain ⟨ρ, hρ, -⟩ := exists_mem_eq_of_mem_genericValues hc
    exact hρ
  rw [halfGenericMax, h, Set.image_empty, Real.sSup_empty]

/-- For a group generated by `n` elements the generic values on any set of representations lie
between `-3` and `3 n - 3`. -/
theorem genericValues_subset_Icc {n : ℕ} {s : Fin n → Γ}
    (hs : Subgroup.closure (Set.range s) = ⊤) (S : Set (Γ →* specialUnitaryGroup (Fin 2) ℂ)) :
    genericValues S ⊆ Set.Icc (-3 : ℤ) (3 * (n : ℤ) - 3) :=
  genericValues_subset_Icc_of_closure_eq_top hs S

/-- For a finitely generated group the set of generic values on any set of representations is
finite. -/
theorem finite_genericValues [Group.FG Γ] (S : Set (Γ →* specialUnitaryGroup (Fin 2) ℂ)) :
    (genericValues S).Finite := by
  obtain ⟨n, s, hs⟩ := exists_fin_closure_eq_top (Γ := Γ)
  exact (Set.finite_Icc _ _).subset (genericValues_subset_Icc hs S)

/-! ### Finitely generated groups: the value is half of the largest generic value -/

/-- On an irreducible component `C` of a set `S` there is at most one generic value: two values
of `h¹ - h⁰` that are each taken on a whole non-empty relatively Zariski-open subset of the
component are equal, and they are generic values on `S`. -/
theorem eq_of_generic_on_component {S C : Set (Γ →* specialUnitaryGroup (Fin 2) ℂ)}
    (hC : Maximal (fun D => D ⊆ S ∧
      @IsIrreducible _ (AlgebraicSet.zariskiTopology (coordinateRing Γ)) D) C)
    {U U' : Set (Γ →* specialUnitaryGroup (Fin 2) ℂ)}
    (hU : IsOpen[AlgebraicSet.zariskiTopology (coordinateRing Γ)] U)
    (hU' : IsOpen[AlgebraicSet.zariskiTopology (coordinateRing Γ)] U')
    (hne : (U ∩ C).Nonempty) (hne' : (U' ∩ C).Nonempty) {c c' : ℤ}
    (hc : ∀ ρ ∈ U ∩ C, (h1 ρ : ℤ) - (h0 ρ : ℤ) = c)
    (hc' : ∀ ρ ∈ U' ∩ C, (h1 ρ : ℤ) - (h0 ρ : ℤ) = c') :
    c = c' ∧ c ∈ genericValues S :=
  ⟨generic_unique_of_isIrreducible hC.1.2 hU hU' hne hne' hc hc', C, hC, U, hU, hne, hc⟩

/-- For a finitely generated group, on every irreducible component `C` of a set `S` of
representations the number `h¹ - h⁰` is constant on a non-empty relatively Zariski-open subset:
there it takes its smallest value on `C`, which is a generic value on `S`. -/
theorem exists_mem_genericValues_of_maximal [Group.FG Γ]
    {S C : Set (Γ →* specialUnitaryGroup (Fin 2) ℂ)}
    (hC : Maximal (fun D => D ⊆ S ∧
      @IsIrreducible _ (AlgebraicSet.zariskiTopology (coordinateRing Γ)) D) C) :
    ∃ c ∈ genericValues S, (∃ U : Set (Γ →* specialUnitaryGroup (Fin 2) ℂ),
      IsOpen[AlgebraicSet.zariskiTopology (coordinateRing Γ)] U ∧ (U ∩ C).Nonempty ∧
        ∀ ρ ∈ U ∩ C, (h1 ρ : ℤ) - (h0 ρ : ℤ) = c) ∧
      ∀ ρ ∈ C, c ≤ (h1 ρ : ℤ) - (h0 ρ : ℤ) := by
  obtain ⟨c, ⟨U, hU, hne, hc⟩, hmin⟩ := exists_generic_of_isIrreducible hC.1.2
  exact ⟨c, ⟨C, hC, U, hU, hne, hc⟩, ⟨U, hU, hne, hc⟩, hmin⟩

/-- Every representation of a set `S` lies in an irreducible component of `S`. -/
theorem exists_maximal_mem {S : Set (Γ →* specialUnitaryGroup (Fin 2) ℂ)}
    {ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ} (hρ : ρ ∈ S) :
    ∃ C : Set (Γ →* specialUnitaryGroup (Fin 2) ℂ), Maximal (fun D => D ⊆ S ∧
      @IsIrreducible _ (AlgebraicSet.zariskiTopology (coordinateRing Γ)) D) C ∧ ρ ∈ C := by
  let := AlgebraicSet.zariskiTopology (coordinateRing Γ)
  exact TopologicalSpace.NoetherianSpace.exists_maximal_isIrreducible_mem hρ

/-- For a finitely generated group the irreducible components need not be named: the generic
values on a set `S` are the values that `h¹ - h⁰` takes on all of a non-empty relatively
Zariski-open subset of `S`, the values that it assumes on a Zariski open subset of `S`. -/
theorem genericValues_eq_setOf_isOpen [Group.FG Γ]
    (S : Set (Γ →* specialUnitaryGroup (Fin 2) ℂ)) :
    genericValues S =
      {c : ℤ | ∃ U : Set (Γ →* specialUnitaryGroup (Fin 2) ℂ),
        IsOpen[AlgebraicSet.zariskiTopology (coordinateRing Γ)] U ∧ (U ∩ S).Nonempty ∧
          ∀ ρ ∈ U ∩ S, (h1 ρ : ℤ) - (h0 ρ : ℤ) = c} :=
  genericValues_eq_setOf_exists_isOpen S

/-- For a finitely generated group, a non-empty set of representations has a largest generic
value. -/
theorem exists_isGreatest [Group.FG Γ] {S : Set (Γ →* specialUnitaryGroup (Fin 2) ℂ)}
    (hS : S.Nonempty) : ∃ c : ℤ, IsGreatest (genericValues S) c :=
  exists_isGreatest_genericValues hS

/-- For a finitely generated group and a non-empty set `S` of representations,
`halfGenericMax S` is half of the largest generic value on `S`: the supremum that defines it is
a maximum. -/
theorem isGreatest_halfGenericMax [Group.FG Γ] {S : Set (Γ →* specialUnitaryGroup (Fin 2) ℂ)}
    (hS : S.Nonempty) :
    IsGreatest ((fun c : ℤ => (c : ℝ) / 2) '' genericValues S) (halfGenericMax S) := by
  obtain ⟨c, hc⟩ := exists_isGreatest hS
  have hmono : Monotone fun c : ℤ => (c : ℝ) / 2 := fun a b hab =>
    div_le_div_of_nonneg_right (Int.cast_le.mpr hab) two_pos.le
  have h := hmono.map_isGreatest hc
  rw [halfGenericMax, h.csSup_eq]
  exact h

/-- The source's wording given back.  For a finitely generated group and a non-empty set `S` of
representations, `halfGenericMax S` is half of the largest value that `h¹ - h⁰` assumes on a
Zariski open subset of `S`: on all of a non-empty relatively Zariski-open subset of `S`, no
irreducible component being named. -/
theorem isGreatest_halfGenericMax_setOf_isOpen [Group.FG Γ]
    {S : Set (Γ →* specialUnitaryGroup (Fin 2) ℂ)} (hS : S.Nonempty) :
    IsGreatest ((fun c : ℤ => (c : ℝ) / 2) '' {c : ℤ |
      ∃ U : Set (Γ →* specialUnitaryGroup (Fin 2) ℂ),
        IsOpen[AlgebraicSet.zariskiTopology (coordinateRing Γ)] U ∧ (U ∩ S).Nonempty ∧
          ∀ ρ ∈ U ∩ S, (h1 ρ : ℤ) - (h0 ρ : ℤ) = c}) (halfGenericMax S) := by
  rw [← genericValues_eq_setOf_isOpen S]
  exact isGreatest_halfGenericMax hS

/-- For a group generated by `n` elements and a non-empty set `S` of representations,
`halfGenericMax S` lies between `-3/2` and `(3 n - 3) / 2`. -/
theorem halfGenericMax_mem_Icc {n : ℕ} {s : Fin n → Γ}
    (hs : Subgroup.closure (Set.range s) = ⊤) {S : Set (Γ →* specialUnitaryGroup (Fin 2) ℂ)}
    (hS : S.Nonempty) :
    halfGenericMax S ∈ Set.Icc (-3 / 2 : ℝ) ((3 * (n : ℝ) - 3) / 2) := by
  have : Group.FG Γ := Group.fg_iff.mpr ⟨Set.range s, hs, Set.finite_range s⟩
  obtain ⟨c, hc, hcd⟩ := (isGreatest_halfGenericMax hS).1
  obtain ⟨h1, h2⟩ := genericValues_subset_Icc hs S hc
  rw [← hcd]
  have h1' : (-3 : ℝ) ≤ (c : ℝ) := by exact_mod_cast h1
  have h2' : (c : ℝ) ≤ 3 * (n : ℝ) - 3 := by exact_mod_cast h2
  constructor
  · change (-3 : ℝ) / 2 ≤ (c : ℝ) / 2
    linarith
  · change (c : ℝ) / 2 ≤ (3 * (n : ℝ) - 3) / 2
    linarith

/-! ### Representations bound the value from below -/

/-- For a finitely generated group, every representation `ρ` of a set `S` bounds the value on
`S` from below: `-h⁰(ρ) / 2 ≤ halfGenericMax S`. -/
theorem neg_h0_div_two_le [Group.FG Γ] {S : Set (Γ →* specialUnitaryGroup (Fin 2) ℂ)}
    {ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ} (hρ : ρ ∈ S) :
    -(h0 ρ : ℝ) / 2 ≤ halfGenericMax S :=
  neg_h0_div_two_le_halfGenericMax hρ

/-- A finitely generated group with an irreducible representation in `SU(2)`, one with
`h⁰ = 0`, has a non-negative value on the set of all representations. -/
theorem halfGenericMax_univ_nonneg_of_h0_eq_zero [Group.FG Γ]
    {ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ} (h : h0 ρ = 0) :
    0 ≤ halfGenericMax (Set.univ : Set (Γ →* specialUnitaryGroup (Fin 2) ℂ)) := by
  have := neg_h0_div_two_le (S := Set.univ) (Set.mem_univ ρ)
  rw [h] at this
  simpa using this

/-- A finitely generated perfect group with a non-trivial representation in `SU(2)` has a
non-negative value on the set of all representations: the representation is not abelian, hence
irreducible.  The fundamental group of an integral homology sphere is perfect; this is the step
from a non-trivial representation to the growth of the quantum invariants. -/
theorem halfGenericMax_univ_nonneg_of_commutator_eq_top [Group.FG Γ] (hΓ : commutator Γ = ⊤)
    {ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ} (hρ : ρ ≠ 1) :
    0 ≤ halfGenericMax (Set.univ : Set (Γ →* specialUnitaryGroup (Fin 2) ℂ)) :=
  halfGenericMax_univ_nonneg_of_h0_eq_zero (h0_eq_zero_of_commutator_eq_top hΓ hρ)

/-- A finitely generated group has the value `-3/2` of the trivial group on the set of all its
representations exactly when each of its representations in `SU(2)` is central, with the values
`1` and `-1` only: a representation that is not central gives at least `-1/2`. -/
theorem halfGenericMax_univ_eq_neg_three_halves_iff [Group.FG Γ] :
    halfGenericMax (Set.univ : Set (Γ →* specialUnitaryGroup (Fin 2) ℂ)) = -3 / 2 ↔
      ∀ (ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ) (g : Γ), (ρ g).1 = 1 ∨ (ρ g).1 = -1 := by
  constructor
  · intro hd ρ
    by_contra hρ
    have h3 : h0 ρ ≠ 3 := fun h => hρ ((h0_eq_three_iff ρ).mp h)
    have h1 : h0 ρ ≤ 1 := by
      rcases h0_eq_zero_or_one_or_three ρ with h | h | h <;> omega
    have h1' : (h0 ρ : ℝ) ≤ 1 := by exact_mod_cast h1
    have := neg_h0_div_two_le (S := Set.univ) (Set.mem_univ ρ)
    rw [hd] at this
    linarith
  · intro h
    rw [halfGenericMax_univ_eq_of_forall (c := -3) fun ρ => by
      rw [h1_eq_zero_of_forall_central h ρ, (h0_eq_three_iff ρ).mpr (h ρ)]
      norm_num]
    norm_num

/-! ### The 3-sphere, `S¹ × S²` and connected sums -/

/-- The trivial group has the value `-3/2`: its only representation has `h⁰ = 3` and `h¹ = 0`.
This is the growth rate of the invariant of the 3-sphere. -/
theorem halfGenericMax_univ_of_subsingleton [Subsingleton Γ] :
    halfGenericMax (Set.univ : Set (Γ →* specialUnitaryGroup (Fin 2) ℂ)) = -3 / 2 := by
  rw [halfGenericMax_univ_eq_of_forall h1_sub_h0_of_subsingleton]
  norm_num

/-- The group with one element has the value `-3/2`. -/
theorem halfGenericMax_univ_unit : halfGenericMax (allReps Unit) = -3 / 2 :=
  halfGenericMax_univ_of_subsingleton

/-- The only generic value of `h¹ - h⁰` on the representations of the infinite cyclic group is
`0`. -/
theorem genericValues_univ_int : genericValues (allReps (Multiplicative ℤ)) = {0} :=
  genericValues_eq_singleton Set.univ_nonempty fun ρ _ => by rw [h1_int, sub_self]

/-- The infinite cyclic group has the value `0`: `h¹ = h⁰` at every representation. This is the
growth rate of the invariant of `S¹ × S²`, which is constant. -/
theorem halfGenericMax_univ_int : halfGenericMax (allReps (Multiplicative ℤ)) = 0 := by
  rw [halfGenericMax_univ_eq_of_forall (c := 0) fun ρ => by rw [h1_int, sub_self]]
  norm_num

/-- The free group on `n` generators has the value `(3 n - 3) / 2`. This is the growth rate of
the invariant of the connected sum of `n` copies of `S¹ × S²`. -/
theorem halfGenericMax_univ_freeGroup (n : ℕ) :
    halfGenericMax (allReps (FreeGroup (Fin n))) = (3 * (n : ℝ) - 3) / 2 := by
  rw [halfGenericMax_univ_eq_of_forall (c := 3 * (n : ℤ) - 3) fun ρ => by
    rw [h1_sub_h0_free, Fintype.card_fin]]
  push_cast
  ring

/-! ### Finite groups -/

/-- For a finite group `h¹` vanishes, and the value on the set of all representations is minus
half of the smallest value of `h⁰`. -/
theorem halfGenericMax_univ_of_finite [Finite Γ] (ρ₀ : Γ →* specialUnitaryGroup (Fin 2) ℂ)
    (hmin : ∀ ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ, h0 ρ₀ ≤ h0 ρ) :
    halfGenericMax (Set.univ : Set (Γ →* specialUnitaryGroup (Fin 2) ℂ)) =
      -(h0 ρ₀ : ℝ) / 2 := by
  have h := halfGenericMax_eq_of_isGreatest (S := (Set.univ : Set (Γ →* _)))
    (by rw [genericValues_univ]; exact isGreatest_generic_of_finite ρ₀ hmin)
  rw [Int.cast_neg, Int.cast_natCast] at h
  exact h

/-- The quaternion group of order eight has the value `0`: it has an irreducible representation
in `SU(2)`. -/
theorem halfGenericMax_univ_quaternionGroup :
    halfGenericMax (allReps (QuaternionGroup 2)) = 0 := by
  have h0q : h0 quatRep = 0 := by
    apply h0_eq_zero_of_not_commute quatRep (g := QuaternionGroup.a 1) (h := QuaternionGroup.xa 0)
    rw [quatRep_a_one, quatRep_xa_zero]
    exact diagI_mul_rotJ_ne
  rw [halfGenericMax_univ_of_finite quatRep fun ρ => by rw [h0q]; exact Nat.zero_le _, h0q]
  norm_num

/-- The cyclic group of order four generated by `diag(i, -i)` has the two generic values `-3`
and `-1` on the set of all its representations: the representations `1` and `-1` are isolated
points with `h⁰ = 3`, and the others form one conjugacy class with `h⁰ = 1`. -/
theorem genericValues_univ_cyclicFour : genericValues (allReps cyclicFour) = {-3, -1} := by
  rw [genericValues_univ]
  exact generic_zpowers_diagI

/-- The cyclic group of order four has the value `-1/2`: half of the larger of its two generic
values. -/
theorem halfGenericMax_univ_cyclicFour : halfGenericMax (allReps cyclicFour) = -1 / 2 := by
  have h := halfGenericMax_eq_of_isGreatest (S := (Set.univ : Set (cyclicFour →* _)))
    (by rw [genericValues_univ]; exact isGreatest_generic_zpowers_diagI)
  rw [Int.cast_neg, Int.cast_one] at h
  exact h

/-- A finitely generated group in which every square is trivial has the value `-3/2`: a matrix
of `SU(2)` whose square is `1` is `1` or `-1`, so that every representation is central. -/
theorem halfGenericMax_univ_of_forall_mul_self_eq_one [Group.FG Γ] (h : ∀ g : Γ, g * g = 1) :
    halfGenericMax (Set.univ : Set (Γ →* specialUnitaryGroup (Fin 2) ℂ)) = -3 / 2 :=
  halfGenericMax_univ_eq_neg_three_halves_iff.mpr fun ρ g =>
    eq_one_or_eq_neg_one_of_mul_self_eq_one (ρ g) (by rw [← map_mul, h, map_one])

/-- The group of order two has the value `-3/2`, like the trivial group: its two representations
in `SU(2)` are central. It is the group of real projective 3-space, the lens space `L(2, 1)`. -/
theorem halfGenericMax_univ_cyclicTwo :
    halfGenericMax (allReps (Multiplicative (ZMod 2))) = -3 / 2 :=
  halfGenericMax_univ_of_forall_mul_self_eq_one fun g => by
    revert g
    decide

/-! ### Free abelian groups: the largest generic value is not the largest value -/

/-- The only generic value of `h¹ - h⁰` on the representations of the free abelian group of rank
`n ≥ 1` is `n - 1`, the value at the representations that are not central. -/
theorem genericValues_univ_freeAbelian {n : ℕ} (hn : 1 ≤ n) :
    genericValues (allReps (Multiplicative (Fin n → ℤ))) = {(n : ℤ) - 1} := by
  rw [genericValues_univ]
  exact generic_freeAbelian hn

/-- The free abelian group of rank `n ≥ 1` has the value `(n - 1) / 2`. -/
theorem halfGenericMax_univ_freeAbelian {n : ℕ} (hn : 1 ≤ n) :
    halfGenericMax (allReps (Multiplicative (Fin n → ℤ))) = ((n : ℝ) - 1) / 2 := by
  rw [halfGenericMax, genericValues_univ_freeAbelian hn, Set.image_singleton, csSup_singleton]
  push_cast
  ring

/-- At the trivial representation of the free abelian group of rank `n`, `h¹ - h⁰ = 3 n - 3`.
For `n ≥ 2` this is more than the generic value `n - 1`: the values of `h¹ - h⁰` at special
representations do not count on the set of all representations. -/
theorem h1_sub_h0_one_freeAbelian (n : ℕ) :
    (h1 (1 : Multiplicative (Fin n → ℤ) →* specialUnitaryGroup (Fin 2) ℂ) : ℤ) -
      (h0 (1 : Multiplicative (Fin n → ℤ) →* specialUnitaryGroup (Fin 2) ℂ) : ℤ) =
        3 * (n : ℤ) - 3 := by
  rw [h1_one_freeAbelian, h0_one]
  push_cast
  ring

/-- The group `ℤ³` of the 3-torus has the value `1`; the quantum invariant of the 3-torus is the
dimension `r - 1` of the space of the torus. The value `6` of `h¹ - h⁰` at the trivial
representation would give `3`. -/
theorem halfGenericMax_univ_freeAbelian_three :
    halfGenericMax (allReps (Multiplicative (Fin 3 → ℤ))) = 1 := by
  rw [halfGenericMax_univ_freeAbelian (by norm_num)]
  norm_num

/-- The trivial representation of `ℤ³`, taken as a set by itself, has the value `3`: on a set
with one point every value is generic. -/
theorem halfGenericMax_singleton_one_freeAbelian_three :
    halfGenericMax
      {ρ : Multiplicative (Fin 3 → ℤ) →* specialUnitaryGroup (Fin 2) ℂ | ρ = 1} = 3 := by
  change halfGenericMax {(1 : Multiplicative (Fin 3 → ℤ) →* specialUnitaryGroup (Fin 2) ℂ)} = 3
  rw [halfGenericMax_eq_of_forall (Set.singleton_nonempty _) (c := 6) fun σ hσ => by
    rw [Set.mem_singleton_iff.mp hσ, h1_sub_h0_one_freeAbelian]
    norm_num]
  norm_num

/-- The group `ℤ² ⋊ ℤ` of the mapping torus of the diffeomorphism `-Id` of the torus, in which
a generator of `ℤ` acts on `ℤ²` by inversion: the largest generic value of `h¹ - h⁰` on its
representations is `2`. It is taken where the image of `ℤ²` is not central. -/
theorem isGreatest_genericValues_univ_negIdTorus :
    IsGreatest (genericValues (allReps
      (Multiplicative (Fin 2 → ℤ) ⋊[zpowersHom _ (MulEquiv.inv _)] Multiplicative ℤ))) 2 :=
  NegIdTorusGroup.isGreatest_genericValues_univ

/-- The group `ℤ² ⋊ ℤ` of the mapping torus of `-Id` has the value `1`; the quantum invariant of
this manifold is `r - 1`. -/
theorem halfGenericMax_univ_negIdTorus :
    halfGenericMax (allReps
      (Multiplicative (Fin 2 → ℤ) ⋊[zpowersHom _ (MulEquiv.inv _)] Multiplicative ℤ)) = 1 :=
  NegIdTorusGroup.halfGenericMax_univ

/-- The group `ℤ² ⋊ ℤ` of the mapping torus of `-Id` has a representation with `h¹ - h⁰ = 4`,
more than the largest generic value `2`: the one that is trivial on `ℤ²` and sends the generator
of `ℤ` to `diag(i, -i)`. Taken as a set by itself it has the value `2`, so that the largest value
of `h¹ - h⁰` over all representations would give at least `2` in place of `1`. -/
theorem exists_h1_sub_h0_eq_four_negIdTorus :
    ∃ ρ : (Multiplicative (Fin 2 → ℤ) ⋊[zpowersHom _ (MulEquiv.inv _)] Multiplicative ℤ) →*
        specialUnitaryGroup (Fin 2) ℂ,
      (h1 ρ : ℤ) - (h0 ρ : ℤ) = 4 ∧ halfGenericMax {ρ} = 2 := by
  refine ⟨NegIdTorusGroup.specialHom, NegIdTorusGroup.h1_sub_h0_specialHom, ?_⟩
  have h := NegIdTorusGroup.h1_sub_h0_specialHom
  rw [halfGenericMax_singleton]
  have h' : ((h1 NegIdTorusGroup.specialHom : ℤ) : ℝ) - ((h0 NegIdTorusGroup.specialHom : ℤ) : ℝ)
      = 4 := by exact_mod_cast h
  push_cast at h'
  rw [h']
  norm_num

/-! ### Sets of representations: the parts of the space of flat connections -/

/-- On the set of the central representations of a finite group, those with values `1` and `-1`
only, the value is `-3/2`. -/
theorem halfGenericMax_central_of_finite [Finite Γ] :
    halfGenericMax {ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ |
      ∀ g : Γ, (ρ g).1 = 1 ∨ (ρ g).1 = -1} = -3 / 2 := by
  have hne : ({ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ |
      ∀ g : Γ, (ρ g).1 = 1 ∨ (ρ g).1 = -1}).Nonempty := ⟨1, fun g => Or.inl rfl⟩
  rw [halfGenericMax_eq_of_forall hne (c := -3) fun ρ hρ => by
    rw [h1_eq_zero_of_finite, (h0_eq_three_iff ρ).mpr hρ]
    norm_num]
  norm_num

/-- On the set of the representations of the cyclic group of order four that are not central the
value is `-1/2`: there `h¹ = 0` and `h⁰ = 1`. Together with the central representations, of value
`-3/2`, this gives the value `-1/2` of the set of all representations, the larger of the two. -/
theorem halfGenericMax_not_central_cyclicFour :
    halfGenericMax {ρ : cyclicFour →* specialUnitaryGroup (Fin 2) ℂ |
      ¬ ∀ g : cyclicFour, (ρ g).1 = 1 ∨ (ρ g).1 = -1} = -1 / 2 := by
  have := finite_cyclicFour
  have hne : ({ρ : cyclicFour →* specialUnitaryGroup (Fin 2) ℂ |
      ¬ ∀ g : cyclicFour, (ρ g).1 = 1 ∨ (ρ g).1 = -1}).Nonempty := by
    refine ⟨cyclicFour.subtype, fun h => ?_⟩
    have h3 := (h0_eq_three_iff cyclicFour.subtype).mpr h
    have h1 : h0 cyclicFour.subtype = 1 := h0_subtype_zpowers_diagI
    omega
  rw [halfGenericMax_eq_of_forall hne (c := -1) fun ρ hρ => by
    have h3 : h0 ρ ≠ 3 := fun h => hρ ((h0_eq_three_iff ρ).mp h)
    have h0' := h0_ne_zero_of_comm
      (fun g h : cyclicFour => mul_comm' (M := Subgroup.zpowers diagI) g h) ρ
    rw [h1_eq_zero_of_finite]
    rcases h0_eq_zero_or_one_or_three ρ with h | h | h
    · exact absurd h h0'
    · rw [h]; norm_num
    · exact absurd h h3]
  norm_num

/-- If two disjoint sets of representations are both relatively Zariski-open in their union, the
generic values on the union are those on the one set together with those on the other. -/
theorem genericValues_union_eq {S T V W : Set (Γ →* specialUnitaryGroup (Fin 2) ℂ)}
    (hV : IsOpen[AlgebraicSet.zariskiTopology (coordinateRing Γ)] V)
    (hW : IsOpen[AlgebraicSet.zariskiTopology (coordinateRing Γ)] W) (hS : V ∩ (S ∪ T) = S)
    (hT : W ∩ (S ∪ T) = T) (hST : Disjoint S T) :
    genericValues (S ∪ T) = genericValues S ∪ genericValues T :=
  genericValues_union hV hW hS hT hST

/-- For a finitely generated group, if two disjoint non-empty sets of representations are both
relatively Zariski-open in their union, the value on the union is the larger of the two
values. -/
theorem halfGenericMax_union [Group.FG Γ] {S T V W : Set (Γ →* specialUnitaryGroup (Fin 2) ℂ)}
    (hV : IsOpen[AlgebraicSet.zariskiTopology (coordinateRing Γ)] V)
    (hW : IsOpen[AlgebraicSet.zariskiTopology (coordinateRing Γ)] W) (hS : V ∩ (S ∪ T) = S)
    (hT : W ∩ (S ∪ T) = T) (hST : Disjoint S T) (hSne : S.Nonempty) (hTne : T.Nonempty) :
    halfGenericMax (S ∪ T) = max (halfGenericMax S) (halfGenericMax T) := by
  obtain ⟨a, ha⟩ := exists_isGreatest hSne
  obtain ⟨b, hb⟩ := exists_isGreatest hTne
  have hab : IsGreatest (genericValues (S ∪ T)) (max a b) := by
    rw [genericValues_union_eq hV hW hS hT hST]
    exact ha.union hb
  rw [halfGenericMax_eq_of_isGreatest ha, halfGenericMax_eq_of_isGreatest hb,
    halfGenericMax_eq_of_isGreatest hab]
  rcases le_total a b with h | h
  · have h' : (a : ℝ) ≤ b := by exact_mod_cast h
    rw [max_eq_right h, max_eq_right (by linarith)]
  · have h' : (b : ℝ) ≤ a := by exact_mod_cast h
    rw [max_eq_left h, max_eq_left (by linarith)]

/-! ### Invariance -/

/-- Isomorphic groups have the same generic values on the sets of all their representations. -/
theorem genericValues_univ_eq_of_mulEquiv {Γ' : Type*} [Group Γ'] (e : Γ ≃* Γ') :
    genericValues (Set.univ : Set (Γ →* specialUnitaryGroup (Fin 2) ℂ)) =
      genericValues (Set.univ : Set (Γ' →* specialUnitaryGroup (Fin 2) ℂ)) := by
  rw [genericValues_univ, genericValues_univ]
  exact generic_eq_of_mulEquiv e

/-- Isomorphic groups have the same value on the sets of all their representations. -/
theorem halfGenericMax_univ_eq_of_mulEquiv {Γ' : Type*} [Group Γ'] (e : Γ ≃* Γ') :
    halfGenericMax (Set.univ : Set (Γ →* specialUnitaryGroup (Fin 2) ℂ)) =
      halfGenericMax (Set.univ : Set (Γ' →* specialUnitaryGroup (Fin 2) ℂ)) := by
  rw [halfGenericMax, halfGenericMax, genericValues_univ_eq_of_mulEquiv e]

end HalfGenericMaxSanity

end SU2Rep
