import Canon.RepresentationTheory.FiniteGroup.ProjectiveCharacter
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RepresentationTheory.FinGroupCharZero
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Algebra.Group.ConjFinite
import Mathlib.Tactic.Module

open CategoryTheory

namespace ProjectiveCharacterSanity

/-- The trivial one-dimensional representation of `G` on `ℂ`. -/
noncomputable abbrev trivRep (G : Type) [Group G] : FDRep ℂ G :=
  FDRep.of (Representation.trivial ℂ G ℂ)

/-- The sign representation `u ↦ u` of `ℤˣ = {±1}` on `ℂ`. -/
noncomputable abbrev signRep : FDRep ℂ ℤˣ :=
  FDRep.of ((algebraMap ℂ (Module.End ℂ ℂ) : ℂ →* Module.End ℂ ℂ).comp
    ((Int.castRingHom ℂ : ℤ →* ℂ).comp (Units.coeHom ℤ)))

lemma char_trivRep (G : Type) [Group G] (g : G) : (trivRep G).character g = 1 := by
  simp [FDRep.character, FDRep.of_ρ']

lemma char_signRep (g : ℤˣ) : signRep.character g = ((g : ℤ) : ℂ) := by
  rcases Int.units_eq_one_or g with rfl | rfl <;> simp [FDRep.character, FDRep.of_ρ']

lemma simple_trivRep (G : Type) [Group G] [Fintype G] : Simple (trivRep G) := by
  have : NeZero (Nat.card G : ℂ) := ⟨Nat.cast_ne_zero.2 Nat.card_pos.ne'⟩
  rw [FDRep.simple_iff_char_is_norm_one]
  simp [char_trivRep, Nat.card_eq_fintype_card]

lemma simple_signRep : Simple signRep := by
  have : NeZero (Nat.card ℤˣ : ℂ) := ⟨Nat.cast_ne_zero.2 Nat.card_pos.ne'⟩
  rw [FDRep.simple_iff_char_is_norm_one]
  have h : ∀ g : ℤˣ, signRep.character g * signRep.character g⁻¹ = 1 := fun g => by
    rw [char_signRep, char_signRep, ← Int.cast_mul, ← Units.val_mul, mul_inv_cancel,
      Units.val_one, Int.cast_one]
  rw [Finset.sum_congr rfl fun g _ => h g]
  simp [Nat.card_eq_fintype_card]

/-- The trivial group has exactly one irreducible complex representation: `r(1) = 1`. -/
theorem numIrreducible_unit : FDRep.numIrreducible ℂ Unit = 1 := by
  have : NeZero (Nat.card Unit : ℂ) := ⟨by simp⟩
  have : Invertible (Nat.card Unit : ℂ) := invertibleOfNonzero (NeZero.ne _)
  have hdim : ∀ V : FDRep ℂ Unit, Simple V → (Module.finrank ℂ V : ℂ) ≠ 0 := by
    intro V hV h0
    have h := (FDRep.simple_iff_char_is_norm_one V).1 hV
    rw [Fintype.sum_unique] at h
    change V.character 1 * V.character 1⁻¹ = _ at h
    rw [inv_one, FDRep.char_one, h0, zero_mul] at h
    simp at h
  have key : ∀ V W : FDRep ℂ Unit, Simple V → Simple W → Nonempty (V ≅ W) := by
    intro V W hV hW
    by_contra hne
    have h := FDRep.char_orthonormal V W
    rw [if_neg hne, Fintype.sum_unique] at h
    change _ * (V.character 1 * W.character 1⁻¹) = _ at h
    rw [inv_one, FDRep.char_one, FDRep.char_one, Nat.card_unique, Nat.cast_one, inv_one,
      one_mul] at h
    exact mul_ne_zero (hdim V hV) (hdim W hW) h
  show Nat.card (Quot fun V W : {V : FDRep ℂ Unit // Simple V} => Nonempty (V.1 ≅ W.1)) = 1
  rw [Nat.card_eq_one_iff_unique]
  refine ⟨⟨fun a b => ?_⟩, ⟨Quot.mk _ ⟨trivRep Unit, simple_trivRep Unit⟩⟩⟩
  obtain ⟨V⟩ := a
  obtain ⟨W⟩ := b
  exact Quot.sound (key _ _ V.2 W.2)

/-- The trivial and the sign representation of `ℤˣ ≅ ℤ/2` are distinct classes of irreducible
representations. -/
theorem irreducibleClass_trivRep_ne_signRep :
    (Quot.mk _ ⟨trivRep ℤˣ, simple_trivRep ℤˣ⟩ : FDRep.IrreducibleClass ℂ ℤˣ) ≠
      Quot.mk _ ⟨signRep, simple_signRep⟩ := by
  intro h
  have h' := congrArg (Quot.lift (fun V : {V : FDRep ℂ ℤˣ // Simple V} => V.1.character (-1))
    (fun V W hVW => hVW.elim fun i => congrFun (FDRep.char_iso i) (-1))) h
  change (trivRep ℤˣ).character (-1) = signRep.character (-1) at h'
  rw [char_trivRep, char_signRep] at h'
  norm_num at h'

lemma sum_units_int (f : ℤˣ → ℂ) : ∑ g : ℤˣ, f g = f 1 + f (-1) := by
  rw [UnitsInt.univ, Finset.sum_pair (by decide)]

/-- Every irreducible complex representation of `ℤˣ` is isomorphic to the trivial or to the
sign representation: its character is orthogonal to neither. -/
lemma nonempty_iso_trivRep_or_signRep (V : FDRep ℂ ℤˣ) (hV : Simple V) :
    Nonempty (V ≅ trivRep ℤˣ) ∨ Nonempty (V ≅ signRep) := by
  have : NeZero (Nat.card ℤˣ : ℂ) := ⟨Nat.cast_ne_zero.2 Nat.card_pos.ne'⟩
  have : Invertible (Nat.card ℤˣ : ℂ) := invertibleOfNonzero (NeZero.ne _)
  have := simple_trivRep ℤˣ
  have := simple_signRep
  by_contra hne
  rw [not_or] at hne
  have h1 := FDRep.char_orthonormal V (trivRep ℤˣ)
  have h2 := FDRep.char_orthonormal V signRep
  have h3 := (FDRep.simple_iff_char_is_norm_one V).1 hV
  rw [if_neg hne.1, sum_units_int] at h1
  rw [if_neg hne.2, sum_units_int] at h2
  rw [sum_units_int] at h3
  simp only [inv_one, inv_neg_one, char_trivRep, char_signRep, mul_one] at h1 h2 h3
  have hc : ((Nat.card ℤˣ : ℕ) : ℂ) = 2 := by simp [Nat.card_eq_fintype_card]
  rw [hc] at h1 h2 h3
  have e1 : V.character 1 + V.character (-1) = 0 := by
    simpa using h1
  have e2 : V.character 1 - V.character (-1) = 0 := by
    have h2' : V.character 1 * (((1 : ℤˣ) : ℤ) : ℂ) +
        V.character (-1) * (((-1 : ℤˣ) : ℤ) : ℂ) = 0 := by
      simpa using h2
    rw [Units.val_one, Units.val_neg, Units.val_one] at h2'
    push_cast at h2'
    linear_combination h2'
  have a : V.character 1 = 0 := by linear_combination (e1 + e2) / 2
  have b : V.character (-1) = 0 := by linear_combination (e1 - e2) / 2
  rw [a, b] at h3
  norm_num at h3

/-- The group `ℤˣ` of order two has exactly two irreducible complex representations, the
trivial and the sign representation, both of dimension one: `r(ℤ/2) = 2`, the number of its
conjugacy classes. A count of the dimensions that occur would give `1`. -/
theorem numIrreducible_units_int : FDRep.numIrreducible ℂ ℤˣ = 2 := by
  show Nat.card (Quot fun V W : {V : FDRep ℂ ℤˣ // Simple V} => Nonempty (V.1 ≅ W.1)) = 2
  rw [Nat.card_eq_two_iff]
  refine ⟨Quot.mk _ ⟨trivRep ℤˣ, simple_trivRep ℤˣ⟩, Quot.mk _ ⟨signRep, simple_signRep⟩,
    irreducibleClass_trivRep_ne_signRep, ?_⟩
  refine Set.eq_univ_of_forall fun c => ?_
  obtain ⟨V⟩ := c
  rcases nonempty_iso_trivRep_or_signRep V.1 V.2 with h | h
  · exact Or.inl (Quot.sound h)
  · exact Or.inr (Quot.sound h)

/-- `(ℤ/3)²`, written multiplicatively. -/
abbrev Z3sq : Type := Multiplicative (ZMod 3 × ZMod 3)

/-- The cocycle `c(a,b) = ω^{a₂ b₁}` on `(ℤ/3)²`, with values in
`μ₃ ≅ Multiplicative (ℤ/3)`. -/
def omegaCocycle (p : Z3sq × Z3sq) : Multiplicative (ZMod 3) :=
  Multiplicative.ofAdd ((Multiplicative.toAdd p.1).2 * (Multiplicative.toAdd p.2).1)

/-- The element `(1,0)` of `(ℤ/3)²`. -/
def e₁ : Z3sq := Multiplicative.ofAdd (1, 0)

/-- The element `(0,1)` of `(ℤ/3)²`. -/
def e₂ : Z3sq := Multiplicative.ofAdd (0, 1)

lemma e₂_mem : e₂ ∈ Subgroup.centralizer {e₁} :=
  Subgroup.mem_centralizer_singleton_iff.2 (mul_comm _ _)

/-- For `c(a,b) = ω^{a₂ b₁}` on `(ℤ/3)²`,
`ε_{(1,0)}((0,1)) = c((1,0),(0,1)) / c((0,1),(1,0)) = ω⁰ / ω¹ = ω²`. -/
theorem stabilizerChar_omega :
    groupCohomology.stabilizerChar omegaCocycle e₁ ⟨e₂, e₂_mem⟩ =
      Multiplicative.ofAdd 2 := by
  decide

/-- For a coboundary `c(g,h) = b(g) b(h) b(gh)⁻¹`, `ε_g` is the trivial character. -/
theorem stabilizerChar_coboundary {G M : Type*} [Group G] [CommGroup M] (b : G → M) (g : G) :
    groupCohomology.stabilizerChar (fun p => b p.1 * b p.2 / b (p.1 * p.2)) g = 1 := by
  funext ⟨h, hh⟩
  rw [Subgroup.mem_centralizer_singleton_iff] at hh
  simp only [groupCohomology.stabilizerChar, Pi.one_apply, hh, mul_comm (b g), div_self']

/-- `ℤˣ ≅ ℤ/2` has at least two classes of irreducible complex representations (trivial and
sign): classes identified by any morphism (the zero morphism always exists) collapse to one.
Catalogue: qt-def-number-of-irreducible-representations-of-a-finite-group. -/
theorem nontrivial_irreducibleClass_units_int : Nontrivial (FDRep.IrreducibleClass ℂ ℤˣ) :=
  ⟨⟨_, _, irreducibleClass_trivRep_ne_signRep⟩⟩

/-- For `c(a,b) = ω^{a₂ b₁}` on `(ℤ/3)²`, `ε_{(1,0)}((0,1)) = ω⁰ / ω¹ = ω²` (written out).
Catalogue: qt-def-the-character-epsilon-g. -/
theorem stabilizerChar_omega_explicit
    (h : Subgroup.centralizer
      ({Multiplicative.ofAdd ((1, 0) : ZMod 3 × ZMod 3)} : Set (Multiplicative (ZMod 3 × ZMod 3))))
    (hh : (h : Multiplicative (ZMod 3 × ZMod 3)) =
      Multiplicative.ofAdd ((0, 1) : ZMod 3 × ZMod 3)) :
    groupCohomology.stabilizerChar
      (fun p : Multiplicative (ZMod 3 × ZMod 3) × Multiplicative (ZMod 3 × ZMod 3) =>
        Multiplicative.ofAdd ((Multiplicative.toAdd p.1).2 * (Multiplicative.toAdd p.2).1))
      (Multiplicative.ofAdd ((1, 0) : ZMod 3 × ZMod 3)) h = Multiplicative.ofAdd 2 := by
  obtain ⟨h, _⟩ := h
  change h = _ at hh
  subst hh
  rfl

section ClassFunctions

variable (G : Type) [Group G] [Fintype G]

/-- The character of an irreducible class, as a function on the conjugacy classes of `G`. -/
noncomputable def classCharacter : FDRep.IrreducibleClass ℂ G → ConjClasses G → ℂ :=
  Quot.lift (fun V : {V : FDRep ℂ G // Simple V} =>
      Quotient.lift (fun g : G => V.1.character g) (by
        intro a b hab
        obtain ⟨c, rfl⟩ := isConj_iff.1 hab
        exact (V.1.char_conj a c).symm))
    (by
      rintro V W ⟨i⟩
      funext c
      induction c using Quotient.inductionOn with
      | _ g => exact congrFun (FDRep.char_iso i) g)

/-- The pairing `⟨φ, ψ⟩ = ∑_g φ(g) ψ(g⁻¹)` of class functions. -/
noncomputable def classPairing : LinearMap.BilinForm ℂ (ConjClasses G → ℂ) :=
  LinearMap.mk₂ ℂ (fun φ ψ => ∑ g : G, φ (ConjClasses.mk g) * ψ (ConjClasses.mk g⁻¹))
    (fun φ φ' ψ => by simp [add_mul, Finset.sum_add_distrib])
    (fun c φ ψ => by simp [Finset.mul_sum, mul_assoc])
    (fun φ ψ ψ' => by simp [mul_add, Finset.sum_add_distrib])
    (fun c φ ψ => by simp [Finset.mul_sum, mul_left_comm])

open scoped Classical in
lemma classPairing_classCharacter (V W : {V : FDRep ℂ G // Simple V}) :
    classPairing G (classCharacter G (Quot.mk _ V)) (classCharacter G (Quot.mk _ W)) =
      if Nonempty (V.1 ≅ W.1) then (Nat.card G : ℂ) else 0 := by
  have : NeZero (Nat.card G : ℂ) := ⟨Nat.cast_ne_zero.2 Nat.card_pos.ne'⟩
  have : Invertible (Nat.card G : ℂ) := invertibleOfNonzero (NeZero.ne _)
  have := V.2
  have := W.2
  have h := FDRep.char_orthonormal V.1 W.1
  have h' : ∑ g : G, V.1.character g * W.1.character g⁻¹ =
      (Nat.card G : ℂ) * (if Nonempty (V.1 ≅ W.1) then (1 : ℂ) else 0) := by
    rw [← h, ← mul_assoc, mul_inv_cancel₀ (NeZero.ne _), one_mul]
  show ∑ g : G, V.1.character g * W.1.character g⁻¹ = _
  rw [h']
  split_ifs <;> simp

/-- The characters of the irreducible classes of a finite group are linearly independent class
functions (orthogonality of characters). -/
theorem linearIndependent_classCharacter : LinearIndependent ℂ (classCharacter G) := by
  have hcard : (Nat.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Nat.card_pos.ne'
  refine LinearMap.BilinForm.linearIndependent_of_iIsOrtho (B := classPairing G) ?_ ?_
  · rw [LinearMap.BilinForm.iIsOrtho_def]
    rintro ⟨V⟩ ⟨W⟩ hne
    rw [classPairing_classCharacter, if_neg]
    exact fun h => hne (Quot.sound h)
  · rintro ⟨V⟩
    rw [classPairing_classCharacter, if_pos (Nonempty.intro (Iso.refl _))]
    exact hcard

end ClassFunctions

/-- A finite group has finitely many irreducible complex representations up to isomorphism:
their characters are linearly independent in the finite-dimensional space of class functions. -/
theorem finite_irreducibleClass (G : Type) [Group G] [Finite G] :
    Finite (FDRep.IrreducibleClass ℂ G) := by
  have := Fintype.ofFinite G
  have : Finite (ConjClasses G) := Quotient.finite _
  exact (linearIndependent_classCharacter G).finite_of_isNoetherian

/-- For a finite group `G` the number `r(G)` of irreducible complex representations is a
positive integer: there are finitely many classes, and the trivial representation gives one. -/
theorem numIrreducible_pos (G : Type) [Group G] [Finite G] : 0 < FDRep.numIrreducible ℂ G := by
  have := Fintype.ofFinite G
  have := finite_irreducibleClass G
  have : Nonempty (FDRep.IrreducibleClass ℂ G) := ⟨Quot.mk _ ⟨trivRep G, simple_trivRep G⟩⟩
  exact Nat.card_pos

/-- For a finite group `G` the number `r(G)` is at most the number of conjugacy classes of `G`:
the characters of the irreducible classes are linearly independent class functions. -/
theorem numIrreducible_le_card_conjClasses (G : Type) [Group G] [Finite G] :
    FDRep.numIrreducible ℂ G ≤ Nat.card (ConjClasses G) := by
  have := Fintype.ofFinite G
  have : Finite (ConjClasses G) := Quotient.finite _
  have hli := linearIndependent_classCharacter G
  have := hli.finite_of_isNoetherian
  have := Fintype.ofFinite (FDRep.IrreducibleClass ℂ G)
  have := Fintype.ofFinite (ConjClasses G)
  have h := hli.fintype_card_le_finrank
  rw [Module.finrank_fintype_fun_eq_card] at h
  show Nat.card (FDRep.IrreducibleClass ℂ G) ≤ _
  rwa [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]

section SymmetricGroupThree

/-- The matrix of a permutation `σ` of `{0, 1, 2}` on the plane `x₀ + x₁ + x₂ = 0`, in the basis
`e₀ - e₂`, `e₁ - e₂`. -/
def stdMatrix (σ : Equiv.Perm (Fin 3)) : Matrix (Fin 2) (Fin 2) ℤ :=
  fun i j => (if σ (Fin.castSucc j) = Fin.castSucc i then 1 else 0) -
    (if σ 2 = Fin.castSucc i then 1 else 0)

lemma stdMatrix_mul :
    ∀ σ τ : Equiv.Perm (Fin 3), stdMatrix (σ * τ) = stdMatrix σ * stdMatrix τ := by
  decide

lemma stdMatrix_one : stdMatrix 1 = 1 := by decide

/-- The standard two-dimensional representation of the symmetric group `S₃` on the plane
`x₀ + x₁ + x₂ = 0`. -/
noncomputable def stdRep : FDRep ℂ (Equiv.Perm (Fin 3)) :=
  FDRep.of (V := Fin 2 → ℂ)
    { toFun := fun σ => Matrix.toLin' ((stdMatrix σ).map (Int.cast : ℤ → ℂ))
      map_one' := by
        rw [stdMatrix_one, Matrix.map_one _ Int.cast_zero Int.cast_one, Matrix.toLin'_one]
        rfl
      map_mul' := fun σ τ => by
        have h : (stdMatrix σ * stdMatrix τ).map (Int.cast : ℤ → ℂ) =
            (stdMatrix σ).map Int.cast * (stdMatrix τ).map Int.cast :=
          Matrix.map_mul (f := Int.castRingHom ℂ)
        rw [stdMatrix_mul, h, Matrix.toLin'_mul]
        rfl }

/-- The sign representation of the symmetric group `S₃` on `ℂ`. -/
noncomputable def sgnRep : FDRep ℂ (Equiv.Perm (Fin 3)) :=
  FDRep.of ((algebraMap ℂ (Module.End ℂ ℂ) : ℂ →* Module.End ℂ ℂ).comp
    (((Int.castRingHom ℂ : ℤ →* ℂ).comp (Units.coeHom ℤ)).comp Equiv.Perm.sign))

lemma char_stdRep (σ : Equiv.Perm (Fin 3)) :
    stdRep.character σ = ((stdMatrix σ).trace : ℤ) := by
  show LinearMap.trace ℂ _ (Matrix.toLin' ((stdMatrix σ).map (Int.cast : ℤ → ℂ))) = _
  rw [Matrix.trace_toLin'_eq]
  simp [Matrix.trace, Fin.sum_univ_two]

lemma char_sgnRep (σ : Equiv.Perm (Fin 3)) :
    sgnRep.character σ = ((Equiv.Perm.sign σ : ℤ) : ℂ) := by
  show LinearMap.trace ℂ ℂ (algebraMap ℂ (Module.End ℂ ℂ) ((Equiv.Perm.sign σ : ℤ) : ℂ)) = _
  rw [Algebra.algebraMap_eq_smul_one, map_smul, LinearMap.trace_one, Module.finrank_self]
  simp

lemma sum_sq_trace_stdMatrix :
    ∑ σ : Equiv.Perm (Fin 3), (stdMatrix σ).trace * (stdMatrix σ⁻¹).trace = 6 := by
  decide

lemma sum_sq_sign :
    ∑ σ : Equiv.Perm (Fin 3), ((Equiv.Perm.sign σ : ℤˣ) : ℤ) * (Equiv.Perm.sign σ⁻¹ : ℤˣ) = 6 := by
  decide

lemma card_perm_fin_three : (Nat.card (Equiv.Perm (Fin 3)) : ℂ) = 6 := by
  simp [Nat.card_eq_fintype_card, Fintype.card_perm, Nat.factorial]

lemma simple_stdRep : Simple stdRep := by
  have : NeZero (Nat.card (Equiv.Perm (Fin 3)) : ℂ) := ⟨Nat.cast_ne_zero.2 Nat.card_pos.ne'⟩
  rw [FDRep.simple_iff_char_is_norm_one, card_perm_fin_three]
  simp_rw [char_stdRep]
  exact_mod_cast congrArg (Int.cast : ℤ → ℂ) sum_sq_trace_stdMatrix

lemma simple_sgnRep : Simple sgnRep := by
  have : NeZero (Nat.card (Equiv.Perm (Fin 3)) : ℂ) := ⟨Nat.cast_ne_zero.2 Nat.card_pos.ne'⟩
  rw [FDRep.simple_iff_char_is_norm_one, card_perm_fin_three]
  simp_rw [char_sgnRep]
  exact_mod_cast congrArg (Int.cast : ℤ → ℂ) sum_sq_sign

/-- The value of the character of an irreducible class of `S₃` at the transposition `(0 1)`. -/
noncomputable def charAtSwap : FDRep.IrreducibleClass ℂ (Equiv.Perm (Fin 3)) → ℂ :=
  Quot.lift (fun V => V.1.character (Equiv.swap 0 1))
    (fun _ _ h => h.elim fun i => congrFun (FDRep.char_iso i) _)

/-- The symmetric group `S₃`, the smallest non-abelian group, has exactly three irreducible
complex representations up to isomorphism — the trivial one, the sign and the standard
two-dimensional one, told apart by their characters `1`, `-1`, `0` at a transposition — as many
as it has conjugacy classes: `r(S₃) = 3`. -/
theorem numIrreducible_perm_fin_three : FDRep.numIrreducible ℂ (Equiv.Perm (Fin 3)) = 3 := by
  refine le_antisymm ?_ ?_
  · refine (numIrreducible_le_card_conjClasses _).trans ?_
    rw [Nat.card_eq_fintype_card]
    decide
  · have := finite_irreducibleClass (Equiv.Perm (Fin 3))
    let a : FDRep.IrreducibleClass ℂ (Equiv.Perm (Fin 3)) :=
      Quot.mk _ ⟨trivRep _, simple_trivRep _⟩
    let b : FDRep.IrreducibleClass ℂ (Equiv.Perm (Fin 3)) := Quot.mk _ ⟨sgnRep, simple_sgnRep⟩
    let c : FDRep.IrreducibleClass ℂ (Equiv.Perm (Fin 3)) := Quot.mk _ ⟨stdRep, simple_stdRep⟩
    have ha : charAtSwap a = 1 := char_trivRep _ _
    have hb : charAtSwap b = -1 := by
      show sgnRep.character (Equiv.swap 0 1) = -1
      rw [char_sgnRep, Equiv.Perm.sign_swap (by decide)]
      simp
    have hc : charAtSwap c = 0 := by
      show stdRep.character (Equiv.swap 0 1) = 0
      rw [char_stdRep, show (stdMatrix (Equiv.swap 0 1)).trace = 0 by decide]
      simp
    have hab : a ≠ b := fun h => by
      have := congrArg charAtSwap h
      rw [ha, hb] at this
      norm_num at this
    have hac : a ≠ c := fun h => by
      have := congrArg charAtSwap h
      rw [ha, hc] at this
      norm_num at this
    have hbc : b ≠ c := fun h => by
      have := congrArg charAtSwap h
      rw [hb, hc] at this
      norm_num at this
    have := Fintype.ofFinite (FDRep.IrreducibleClass ℂ (Equiv.Perm (Fin 3)))
    show 3 ≤ Nat.card (FDRep.IrreducibleClass ℂ (Equiv.Perm (Fin 3)))
    rw [Nat.card_eq_fintype_card]
    classical
    have hcard : ({a, b, c} : Finset _).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hab, hac]),
        Finset.card_insert_of_notMem (by simp [hbc]), Finset.card_singleton]
    exact hcard.symm.trans_le (Finset.card_le_univ _)

end SymmetricGroupThree

end ProjectiveCharacterSanity
