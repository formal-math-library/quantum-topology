import Canon.RepresentationTheory.FiniteGroup.ProjectiveCharacter
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RepresentationTheory.FinGroupCharZero

namespace ProjectiveCharacterUnitsIntExample

open CategoryTheory

/-- The trivial one-dimensional complex representation of `ℤˣ = {±1}`: every element acts as
the identity of `ℂ`.
See more: dijkgraaf-thesis-geometrical-approach-2d-cft, p. 179, prose (auxiliary; the printed
notion is `r(G)`).

Catalogue: qt-def-number-of-irreducible-representations-of-a-finite-group. -/
noncomputable abbrev trivLine : FDRep ℂ ℤˣ :=
  FDRep.of (Representation.trivial ℂ ℤˣ ℂ)

/-- The sign representation of `ℤˣ = {±1}` on `ℂ`: the unit `u` acts as multiplication by the
integer `u`, so `-1` acts as `-1`.
See more: dijkgraaf-thesis-geometrical-approach-2d-cft, p. 179, prose (auxiliary; the printed
notion is `r(G)`).

Catalogue: qt-def-number-of-irreducible-representations-of-a-finite-group. -/
noncomputable abbrev signLine : FDRep ℂ ℤˣ :=
  FDRep.of ((algebraMap ℂ (Module.End ℂ ℂ) : ℂ →* Module.End ℂ ℂ).comp
    ((Int.castRingHom ℂ : ℤ →* ℂ).comp (Units.coeHom ℤ)))

/-- The character of the trivial line is `1` everywhere.
See more: dijkgraaf-thesis-geometrical-approach-2d-cft, p. 179, prose (auxiliary; the printed
notion is `r(G)`).

Catalogue: qt-def-number-of-irreducible-representations-of-a-finite-group. -/
theorem char_trivLine (g : ℤˣ) : trivLine.character g = 1 := by
  simp [FDRep.character, FDRep.of_ρ']

/-- The character of the sign line at `u` is the integer `u`, seen in `ℂ`.
See more: dijkgraaf-thesis-geometrical-approach-2d-cft, p. 179, prose (auxiliary; the printed
notion is `r(G)`).

Catalogue: qt-def-number-of-irreducible-representations-of-a-finite-group. -/
theorem char_signLine (g : ℤˣ) : signLine.character g = ((g : ℤ) : ℂ) := by
  rcases Int.units_eq_one_or g with rfl | rfl <;> simp [FDRep.character, FDRep.of_ρ']

/-- The trivial line is a simple object of `FDRep ℂ ℤˣ`: its character has norm one.
See more: dijkgraaf-thesis-geometrical-approach-2d-cft, p. 179, prose (auxiliary; the printed
notion is `r(G)`).

Catalogue: qt-def-number-of-irreducible-representations-of-a-finite-group. -/
theorem simple_trivLine : Simple trivLine := by
  have : NeZero (Nat.card ℤˣ : ℂ) := ⟨Nat.cast_ne_zero.2 Nat.card_pos.ne'⟩
  rw [FDRep.simple_iff_char_is_norm_one]
  simp [char_trivLine, Nat.card_eq_fintype_card]

/-- The sign line is a simple object of `FDRep ℂ ℤˣ`: its character has norm one.
See more: dijkgraaf-thesis-geometrical-approach-2d-cft, p. 179, prose (auxiliary; the printed
notion is `r(G)`).

Catalogue: qt-def-number-of-irreducible-representations-of-a-finite-group. -/
theorem simple_signLine : Simple signLine := by
  have : NeZero (Nat.card ℤˣ : ℂ) := ⟨Nat.cast_ne_zero.2 Nat.card_pos.ne'⟩
  rw [FDRep.simple_iff_char_is_norm_one]
  have h : ∀ g : ℤˣ, signLine.character g * signLine.character g⁻¹ = 1 := fun g => by
    rw [char_signLine, char_signLine, ← Int.cast_mul, ← Units.val_mul, mul_inv_cancel,
      Units.val_one, Int.cast_one]
  rw [Finset.sum_congr rfl fun g _ => h g]
  simp [Nat.card_eq_fintype_card]

/-- For a representation `V` of `ℤˣ`, a representation `ρ` of `ℤˣ` on the line `ℂ`, and a
vector `w` of `V` on which each `g` acts by the scalar by which it acts on the line, the map
`c ↦ c • w` is a morphism of representations from the line into `V`.
See more: dijkgraaf-thesis-geometrical-approach-2d-cft, p. 179, prose (auxiliary; the printed
notion is `r(G)`).

Catalogue: qt-def-number-of-irreducible-representations-of-a-finite-group. -/
noncomputable def lineHom (V : FDRep ℂ ℤˣ) (ρ : Representation ℂ ℤˣ ℂ) (w : V)
    (h : ∀ g, V.ρ g w = ρ g 1 • w) : FDRep.of ρ ⟶ V where
  hom := FGModuleCat.ofHom (LinearMap.toSpanSingleton ℂ V w)
  comm g := by
    refine ConcreteCategory.hom_ext _ _ fun c => ?_
    change (ρ g c) • w = V.ρ g (c • w)
    have hc : ρ g c = c * ρ g 1 := by
      rw [← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one]
    rw [map_smul, h g, smul_smul, hc]

/-- A simple representation `V` of `ℤˣ` with a nonzero vector `w` on which each `g` acts by the
scalar by which it acts on a simple line is isomorphic to that line (Schur's lemma).
See more: dijkgraaf-thesis-geometrical-approach-2d-cft, p. 179, prose (the printed
notion is `r(G)`).

Catalogue: qt-def-number-of-irreducible-representations-of-a-finite-group. -/
theorem nonempty_iso_line (V : FDRep ℂ ℤˣ) [Simple V] (ρ : Representation ℂ ℤˣ ℂ)
    [Simple (FDRep.of ρ)] (w : V) (hw : w ≠ 0) (h : ∀ g, V.ρ g w = ρ g 1 • w) :
    Nonempty (V ≅ FDRep.of ρ) := by
  have hne : lineHom V ρ w h ≠ 0 := fun h0 => hw (by
    have h1 := ConcreteCategory.congr_hom h0 (1 : ℂ)
    change (1 : ℂ) • w = 0 at h1
    rwa [one_smul] at h1)
  have := isIso_of_hom_simple hne
  exact ⟨(asIso (lineHom V ρ w h)).symm⟩

/-- The operator of `-1` on a representation of `ℤˣ` squares to the identity.
See more: dijkgraaf-thesis-geometrical-approach-2d-cft, p. 179, prose (auxiliary; the printed
notion is `r(G)`).

Catalogue: qt-def-number-of-irreducible-representations-of-a-finite-group. -/
theorem rho_neg_one_rho_neg_one (V : FDRep ℂ ℤˣ) (v : V) :
    V.ρ (-1) (V.ρ (-1) v) = v := by
  rw [← Module.End.mul_apply, ← map_mul, Int.units_mul_self, map_one, Module.End.one_apply]

/-- Every irreducible complex representation of `ℤˣ = {±1}` is isomorphic to the trivial or to
the sign line.
See more: dijkgraaf-thesis-geometrical-approach-2d-cft, p. 179, prose (auxiliary; the printed
notion is `r(G)`).

Catalogue: qt-def-number-of-irreducible-representations-of-a-finite-group. -/
theorem trivLine_or_signLine (V : FDRep ℂ ℤˣ) [Simple V] :
    Nonempty (V ≅ trivLine) ∨ Nonempty (V ≅ signLine) := by
  have hnt : Nontrivial V := by
    by_contra hn
    rw [not_nontrivial_iff_subsingleton] at hn
    exact id_nonzero V (ConcreteCategory.hom_ext _ _ fun v => Subsingleton.elim _ _)
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  by_cases hs : v + V.ρ (-1) v = 0
  · right
    have hT : V.ρ (-1) v = -v := eq_neg_of_add_eq_zero_right hs
    have := simple_signLine
    refine nonempty_iso_line V _ v hv fun g => ?_
    rcases Int.units_eq_one_or g with rfl | rfl
    · simp
    · simp [hT]
  · left
    have := simple_trivLine
    refine nonempty_iso_line V _ _ hs fun g => ?_
    rcases Int.units_eq_one_or g with rfl | rfl
    · simp
    · simp [rho_neg_one_rho_neg_one, add_comm]

/-- The trivial and the sign line of `ℤˣ` are not isomorphic: their characters at `-1` are `1`
and `-1`.
See more: dijkgraaf-thesis-geometrical-approach-2d-cft, p. 179, prose (the printed
notion is `r(G)`).

Catalogue: qt-def-number-of-irreducible-representations-of-a-finite-group. -/
theorem trivLine_class_ne_signLine_class :
    (Quot.mk _ ⟨trivLine, simple_trivLine⟩ : FDRep.IrreducibleClass ℂ ℤˣ) ≠
      Quot.mk _ ⟨signLine, simple_signLine⟩ := by
  intro h
  have h' := congrArg (Quot.lift (fun V : {V : FDRep ℂ ℤˣ // Simple V} => V.1.character (-1))
    (fun V W hVW => hVW.elim fun i => congrFun (FDRep.char_iso i) (-1))) h
  change trivLine.character (-1) = signLine.character (-1) at h'
  rw [char_trivLine, char_signLine] at h'
  norm_num at h'

/-- `r(ℤ/2) = 2`: the group `ℤˣ = {±1}`, cyclic of order two, has exactly two isomorphism
classes of irreducible complex representations, the trivial and the sign representation. It is
the case `n = 2` of the familiar `r(ℤ/n) = n`, and agrees with the two conjugacy classes of this
abelian group of order two.
See more: dijkgraaf-thesis-geometrical-approach-2d-cft, p. 179, prose.
See more: dijkgraaf-witten-topological-gauge-theories, p. 50, prose.
Catalogue: qt-def-number-of-irreducible-representations-of-a-finite-group. -/
theorem numIrreducible_units_int : FDRep.numIrreducible ℂ ℤˣ = 2 := by
  refine Nat.card_eq_two_iff.2 ⟨_, _, trivLine_class_ne_signLine_class, ?_⟩
  ext q
  refine ⟨fun _ => trivial, fun _ => ?_⟩
  induction q using Quot.ind with
  | mk V =>
    obtain ⟨V, hV⟩ := V
    rcases trivLine_or_signLine V with i | i
    · exact Or.inl (Quot.sound i)
    · exact Or.inr (Quot.sound i)

end ProjectiveCharacterUnitsIntExample
