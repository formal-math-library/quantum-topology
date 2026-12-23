import Canon.RepresentationTheory.FiniteGroup.PerfectIsometry

open MonoidAlgebra MulOpposite

universe u

section Helpers

variable {K : Type u} [Field K] {G : Type*} [Group G]

/-- The one-dimensional representation `g ↦ χ(g)` on `K`. -/
private def lineRep {M : Type*} [Monoid M] (χ : M →* K) : Representation K M K where
  toFun g := χ g • LinearMap.id
  map_one' := by simp only [map_one, one_smul]; rfl
  map_mul' g h := by ext; simp; ring

private lemma character_lineRep {M : Type*} [Monoid M] (χ : M →* K) (g : M) :
    (FDRep.of (lineRep χ)).character g = χ g := by
  simp [FDRep.character, lineRep]

/-- The character `(g, op h) ↦ χ(g) χ(h)` of `G × Gᵐᵒᵖ`. -/
private def biLine (χ : G →* K) : G × Gᵐᵒᵖ →* K where
  toFun x := χ x.1 * χ x.2.unop
  map_one' := by simp
  map_mul' x y := by simp only [Prod.fst_mul, Prod.snd_mul, unop_mul, map_mul]; ring

private lemma mapDomain_op_one : mapDomain op (1 : MonoidAlgebra K G) = 1 := by
  rw [one_def, mapDomain_single, op_one, ← one_def]

private lemma lineRep_mem (χ : G →* K) : (χ : G → K) ∈ blockCharacters (1 : MonoidAlgebra K G) :=
  AddSubgroup.subset_closure ⟨FDRep.of (lineRep χ), map_one _,
    funext fun g => (character_lineRep χ g).symm⟩

private lemma biLine_mem (χ : G →* K) :
    (fun gh : G × G => χ gh.1 * χ gh.2) ∈
      bimoduleCharacters (1 : MonoidAlgebra K G) (1 : MonoidAlgebra K G) :=
  AddSubgroup.subset_closure ⟨FDRep.of (lineRep (biLine χ)), map_one _,
    by rw [mapDomain_op_one, map_one],
    funext fun gh => by rw [character_lineRep]; rfl⟩

/-- If `e` acts as `1` and `e = 0`, every operator of the representation is `0`. -/
private lemma endo_eq_zero_of_zero_eq_one {V : Type*} [AddCommGroup V] [Module K V]
    (h : (0 : Module.End K V) = 1) (T : Module.End K V) : T = 0 := by
  rw [← mul_one T, ← h, mul_zero]

/-- The sign character of `ℤˣ`. -/
private def sgn : ℤˣ →* ℚ := (Int.castRingHom ℚ).toMonoidHom.comp (Units.coeHom ℤ)

private lemma orderOf_neg_one_units : orderOf (-1 : ℤˣ) = 2 :=
  orderOf_eq_prime (by decide) (by decide)

private lemma not_isPRegular_neg_one : ¬ IsPRegular 2 (-1 : ℤˣ) := by
  unfold IsPRegular; rw [orderOf_neg_one_units]; decide

private lemma isPRegular_one' (ℓ : ℕ) {M : Type*} [Group M] : IsPRegular ℓ (1 : M) := by
  unfold IsPRegular; rw [orderOf_one]; exact Nat.coprime_one_left ℓ

private lemma card_centralizer_comm {A : Type*} [CommGroup A] [Fintype A] (a : A) :
    Nat.card (Subgroup.centralizer ({a} : Set A)) = Fintype.card A := by
  rw [Subgroup.centralizer_eq_top_iff_subset.2 (by simp [CommGroup.center_eq_top]),
    Subgroup.card_top, Nat.card_eq_fintype_card]

private lemma half_not_mem_bot : (1 / 2 : ℚ) ∉ (⊥ : Subring ℚ) := by
  rintro ⟨n, hn⟩
  have hn' : (n : ℚ) = 1 / 2 := by simpa using hn
  have h : ((2 * n : ℤ) : ℚ) = 1 := by push_cast; rw [hn']; norm_num
  have h' : 2 * n = 1 := by exact_mod_cast h
  omega

open scoped Classical in
/-- The character `μ(g,h) = |A|·[g h = 1]` of the regular bimodule `KA` of a finite abelian `A`. -/
private noncomputable def regChar (K A : Type*) [Field K] [CommGroup A] [Fintype A] :
    A × A → K :=
  fun gh => if gh.1 * gh.2 = 1 then (Fintype.card A : K) else 0

end Helpers

/-- Degenerate: the zero element of `KG` has no modules but `0`, so `R_K(G,0) = 0`.
Catalogue: rt-def-perfect-isometry. -/
theorem MonoidAlgebra.blockCharacters_zero {K : Type u} [Field K] {G : Type*} [Group G] :
    blockCharacters (0 : MonoidAlgebra K G) = ⊥ := by
  refine eq_bot_iff.2 ((AddSubgroup.closure_le _).2 ?_)
  rintro _ ⟨V, hV, rfl⟩
  rw [map_zero] at hV
  refine AddSubgroup.mem_bot.2 (funext fun g => ?_)
  simp [FDRep.character, endo_eq_zero_of_zero_eq_one hV (V.ρ g)]

/-- The sign character of `ℤˣ` is a character of the block `e = 1` of `ℚ[ℤˣ]`.
Catalogue: rt-def-perfect-isometry. -/
theorem MonoidAlgebra.sign_mem_blockCharacters_one :
    (fun u : ℤˣ => ((u : ℤ) : ℚ)) ∈ blockCharacters (1 : MonoidAlgebra ℚ ℤˣ) :=
  lineRep_mem sgn

/-- Degenerate: with `f = 0` on the right there are no bimodules but `0`.
Catalogue: rt-def-perfect-isometry. -/
theorem MonoidAlgebra.bimoduleCharacters_zero_right {K : Type u} [Field K] {G H : Type*} [Group G]
    [Group H] (e : MonoidAlgebra K G) : bimoduleCharacters e (0 : MonoidAlgebra K H) = ⊥ := by
  refine eq_bot_iff.2 ((AddSubgroup.closure_le _).2 ?_)
  rintro _ ⟨V, -, hV, rfl⟩
  rw [mapDomain_zero, map_zero] at hV
  refine AddSubgroup.mem_bot.2 (funext fun gh => ?_)
  simp [FDRep.character, endo_eq_zero_of_zero_eq_one hV (V.ρ (gh.1, op gh.2))]

/-- Degenerate: with `e = 0` on the left there are no bimodules but `0`.
Catalogue: rt-def-perfect-isometry. -/
theorem MonoidAlgebra.bimoduleCharacters_zero_left {K : Type u} [Field K] {G H : Type*} [Group G]
    [Group H] (f : MonoidAlgebra K H) : bimoduleCharacters (0 : MonoidAlgebra K G) f = ⊥ := by
  refine eq_bot_iff.2 ((AddSubgroup.closure_le _).2 ?_)
  rintro _ ⟨V, hV, -, rfl⟩
  rw [map_zero] at hV
  refine AddSubgroup.mem_bot.2 (funext fun gh => ?_)
  simp [FDRep.character, endo_eq_zero_of_zero_eq_one hV (V.ρ (gh.1, op gh.2))]

/-- The character `μ(g,h) = 2·[g h = 1]` of `ℚ[ℤˣ]` as a `(ℚ[ℤˣ], ℚ[ℤˣ])`-bimodule lies in
`R_ℚ((ℤˣ,1),(ℤˣ,1))` (it is `1 ⊗ 1 + sgn ⊗ sgn`).
Catalogue: rt-def-perfect-isometry. -/
theorem MonoidAlgebra.regChar_mem_bimoduleCharacters :
    regChar ℚ ℤˣ ∈ bimoduleCharacters (1 : MonoidAlgebra ℚ ℤˣ) (1 : MonoidAlgebra ℚ ℤˣ) := by
  have h : regChar ℚ ℤˣ = (fun gh : ℤˣ × ℤˣ => (1 : ℤˣ →* ℚ) gh.1 * (1 : ℤˣ →* ℚ) gh.2) +
      fun gh : ℤˣ × ℤˣ => sgn gh.1 * sgn gh.2 := by
    funext ⟨g, h⟩
    rcases Int.units_eq_one_or g with rfl | rfl <;> rcases Int.units_eq_one_or h with rfl | rfl <;>
      simp [regChar, sgn] <;> norm_num
  rw [h]
  exact add_mem (biLine_mem 1) (biLine_mem sgn)

/-- For the regular bimodule of a finite abelian group, `I_μ` is the identity
(`Ind_A^A`); fails without the factor `|H|⁻¹` or with `μ(g,h)` in place of `μ(g,h⁻¹)`.
Catalogue: rt-def-perfect-isometry. -/
theorem bimoduleInduction_regChar {K A : Type*} [Field K] [CharZero K] [CommGroup A] [Fintype A]
    (β : A → K) : bimoduleInduction (regChar K A) β = β := by
  have hA : (Fintype.card A : K) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  funext g
  simp only [bimoduleInduction, regChar, LinearMap.coe_mk, AddHom.coe_mk, ite_mul, zero_mul]
  rw [Finset.sum_eq_single g (fun h _ hh => if_neg fun hc => hh (mul_inv_eq_one.1 hc).symm)
    (fun hg => absurd (Finset.mem_univ g) hg), if_pos (mul_inv_cancel g)]
  exact inv_mul_cancel_left₀ hA _

open scoped Classical in
/-- Induction from the trivial group. For `μ(g, ·) = |G|·[g = 1]` (the character of `KG` as
a `(KG, K)`-bimodule), `I_μ(β)(g) = |G|·β(1)·[g = 1]`, i.e. `Ind_1^G β`; fails when `I_μ` is
normalised by `|G|` instead of `|H|`.
Catalogue: rt-def-perfect-isometry. -/
theorem bimoduleInduction_trivial {K : Type*} [Field K] {G : Type*} [Group G] [Fintype G]
    (β : PUnit → K) :
    bimoduleInduction (fun gh : G × PUnit => if gh.1 = 1 then (Fintype.card G : K) else 0) β =
      fun g => if g = 1 then (Fintype.card G : K) * β PUnit.unit else 0 := by
  funext g
  simp [bimoduleInduction]

/-- The character of the regular bimodule `KA` of a finite abelian group is perfect, for
every `O ⊆ K` and every `ℓ`.
Catalogue: rt-def-perfect-isometry. -/
theorem isPerfectCharacter_regChar {K A : Type*} [Field K] [CharZero K] [CommGroup A] [Fintype A]
    (O : Subring K) (ℓ : ℕ) : IsPerfectCharacter O ℓ (regChar K A) := by
  have hA : (Fintype.card A : K) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have key : ∀ g h : A, regChar K A (g, h) / (Fintype.card A : K) ∈ O := fun g h => by
    unfold regChar; split_ifs
    · rw [div_self hA]; exact O.one_mem
    · rw [zero_div]; exact O.zero_mem
  refine ⟨fun g h => ?_, fun g h => ?_, fun g h hgh => ?_⟩
  · rw [card_centralizer_comm]; exact key g h
  · rw [card_centralizer_comm]; exact key g h
  · have h1 : g * h = 1 := by by_contra hc; exact hgh (by simp [regChar, hc])
    rw [eq_inv_of_mul_eq_one_right h1]
    unfold IsPRegular; rw [orderOf_inv]

/-- Non-instance: the trivial character of `ℤˣ × 1` is not perfect over `O = ℤ` (for `ℓ = 3`),
since `1/|C_{ℤˣ}(1)| = 1/2 ∉ ℤ`; only the left integrality condition fails.
Catalogue: rt-def-perfect-isometry. -/
theorem not_isPerfectCharacter_one_left :
    ¬ IsPerfectCharacter (⊥ : Subring ℚ) 3 (fun _ : ℤˣ × PUnit => (1 : ℚ)) := by
  intro hP
  have h := hP.div_card_centralizer_left_mem 1 PUnit.unit
  rw [card_centralizer_comm, Fintype.card_units_int] at h
  exact half_not_mem_bot (by simpa using h)

/-- Non-instance: the trivial character of `ℤˣ × ℤˣ` is not perfect for `ℓ = 2`, even with
`O = ℚ`: it is nonzero at `(1, -1)`, and `1` is `2`-regular while `-1` is not.
Catalogue: rt-def-perfect-isometry. -/
theorem not_isPerfectCharacter_one_two :
    ¬ IsPerfectCharacter (⊤ : Subring ℚ) 2 (fun _ : ℤˣ × ℤˣ => (1 : ℚ)) := fun hP =>
  not_isPRegular_neg_one ((hP.isPRegular_iff 1 (-1) one_ne_zero).1 (isPRegular_one' 2))

/-- Test (Broué's example `H = G`): the identity of `R_ℚ(ℤˣ, 1)` is a perfect isometry, with
`μ` the character of the regular bimodule, for every `O ⊆ ℚ` and every `ℓ`.
Catalogue: rt-def-perfect-isometry. -/
theorem PerfectIsometry.nonempty_refl_units_int (O : Subring ℚ) (ℓ : ℕ) :
    Nonempty (PerfectIsometry O ℓ (1 : MonoidAlgebra ℚ ℤˣ) (1 : MonoidAlgebra ℚ ℤˣ)) :=
  ⟨{ toAddEquiv := AddEquiv.refl _
     inner_map_map := fun _ _ => rfl
     exists_perfect_character := ⟨regChar ℚ ℤˣ, regChar_mem_bimoduleCharacters,
       isPerfectCharacter_regChar O ℓ, fun β => (bimoduleInduction_regChar (β : ℤˣ → ℚ)).symm⟩ }⟩

/-- Characterisation, easiest instance: a perfect isometry of `R_ℚ(ℤˣ,1)` for `ℓ = 2` sends the
regular character `1 + sgn` (vanishing at the `2`-singular `-1`) to a function vanishing at `-1`.
The translation isometry `β ↦ β(-1 · –)` is an isometry of the form `I_μ` that fails this.
Catalogue: rt-def-perfect-isometry. -/
theorem PerfectIsometry.apply_regular_units_int_neg_one (O : Subring ℚ)
    (P : PerfectIsometry O 2 (1 : MonoidAlgebra ℚ ℤˣ) (1 : MonoidAlgebra ℚ ℤˣ)) :
    (P.toAddEquiv ⟨_, lineRep_mem 1⟩ : ℤˣ → ℚ) (-1) +
      (P.toAddEquiv ⟨_, lineRep_mem sgn⟩ : ℤˣ → ℚ) (-1) = 0 := by
  obtain ⟨μ, -, hμ, hI⟩ := P.exists_perfect_character
  have h0 : μ (-1, 1) = 0 := by
    by_contra h
    exact not_isPRegular_neg_one ((hμ.isPRegular_iff (-1) 1 h).2 (isPRegular_one' 2))
  rw [hI, hI]
  simp [bimoduleInduction, sgn, h0]

/-- `ℤ_(2) ⊆ ℚ`, the rationals with odd denominator. -/
private def ratOddDen : Subring ℚ where
  carrier := {q | ¬ 2 ∣ q.den}
  one_mem' := by simp
  zero_mem' := by simp
  mul_mem' {a b} ha hb h :=
    (Nat.prime_two.dvd_mul.1 (h.trans (Rat.mul_den_dvd a b))).elim ha hb
  add_mem' {a b} ha hb h :=
    (Nat.prime_two.dvd_mul.1 (h.trans (Rat.add_den_dvd a b))).elim ha hb
  neg_mem' {a} ha := by simpa using ha

/-- Inhabitant (Broué §1, Définition 1.1 and the example `H = G` that follows it): for the
`2`-modular system `(ℤ_(2), ℚ, 𝔽₂)` and the cyclic group `ℤˣ` of order `2`, the character
`μ(g,h) = 2·[g h = 1]` of the regular bimodule `ℚ[ℤˣ]` is perfect.
Catalogue: rt-def-perfect-isometry. -/
theorem isPerfectCharacter_regChar_units_int_two :
    IsPerfectCharacter ratOddDen 2 (regChar ℚ ℤˣ) :=
  isPerfectCharacter_regChar ratOddDen 2

/-- Inhabitant (Broué §1, Définition 1.4, the example `H = G`): for the `2`-modular system
`(ℤ_(2), ℚ, 𝔽₂)` the identity of `R_ℚ(ℤˣ, 1)` (the principal, and only, `2`-block of the cyclic
group of order `2`; `R_ℚ(ℤˣ,1)` has rank `2`) is a perfect isometry, `I_μ` for the regular
bimodule character `μ`.
Catalogue: rt-def-perfect-isometry. -/
theorem PerfectIsometry.nonempty_refl_units_int_two :
    Nonempty (PerfectIsometry ratOddDen 2 (1 : MonoidAlgebra ℚ ℤˣ) (1 : MonoidAlgebra ℚ ℤˣ)) :=
  PerfectIsometry.nonempty_refl_units_int ratOddDen 2
