import Canon.RepresentationTheory.Modular.Lattice
import Mathlib.NumberTheory.Padics.PadicIntegers

open Representation Matrix

namespace ModularLatticeSanity

/-- The sign representation of `ℤˣ = {±1}` on `ℤ`, by multiplication. -/
abbrev signRep : Representation ℤ ℤˣ ℤ := ofDistribMulAction ℤ ℤˣ ℤ

/-- The representation of `ℚˣ` on `ℚ` by multiplication. -/
abbrev unitsRep : Representation ℚ ℚˣ ℚ := ofDistribMulAction ℚ ℚˣ ℚ

/-- The `ℤ/4`-module `(ℤ/4)/(2)`, with two elements. -/
abbrev QuotFourTwo := (ℤ ⧸ Ideal.span {(4 : ℤ)}) ⧸ Ideal.span {(2 : ℤ ⧸ Ideal.span {(4 : ℤ)})}

/-- The `k`-th power of the reduction of `f` modulo `J` is induced by `f ^ k`. -/
theorem reduceModIdeal_pow_apply {A M : Type*} [CommRing A] [AddCommGroup M] [Module A M]
    (J : Ideal A) (f : Module.End A M) (k : ℕ) (x : M) :
    (LinearMap.reduceModIdeal J f ^ k) (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk ((f ^ k) x) := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Module.End.mul_apply, LinearMap.reduceModIdeal_apply, ih, pow_succ,
      Module.End.mul_apply]

/-- The trivial `ℤG`-module `ℤ` is an `ℤG`-lattice.
Catalogue: rt-def-rg-lattice. -/
theorem isLattice_trivial_int : (trivial ℤ ℤˣ ℤ).IsLattice :=
  ⟨Module.Free.of_equiv (asModuleEquiv _).symm, Module.Finite.equiv (asModuleEquiv _).symm⟩

/-- The trivial `ℤG`-module `ℤ/2` (finitely generated, not free over `ℤ`) is not an `ℤG`-lattice.
Catalogue: rt-def-rg-lattice. -/
theorem not_isLattice_zmod_two : ¬ (trivial ℤ ℤˣ (ZMod 2)).IsLattice := by
  rintro ⟨hfree, -⟩
  have : Module.Free ℤ (ZMod 2) :=
    Module.Free.of_equiv (asModuleEquiv (trivial ℤ ℤˣ (ZMod 2)))
  have h := (smul_eq_zero_iff_right (two_ne_zero : (2 : ℤ) ≠ 0) (m := (1 : ZMod 2))).1
    (by rw [zsmul_eq_mul]; decide)
  exact absurd h (by decide)

/-- The trivial `ℤG`-module `ℤ^(ℕ)` (free, not finitely generated) is not an `ℤG`-lattice.
Catalogue: rt-def-rg-lattice. -/
theorem not_isLattice_finsupp : ¬ (trivial ℤ ℤˣ (ℕ →₀ ℤ)).IsLattice := by
  rintro ⟨-, hfin⟩
  have : Module.Finite ℤ (ℕ →₀ ℤ) :=
    Module.Finite.equiv (asModuleEquiv (trivial ℤ ℤˣ (ℕ →₀ ℤ)))
  exact Module.not_finite_of_infinite_basis Finsupp.basisSingleOne this

/-- Degenerate case: the zero module `ℤ^0` (free of rank `0`) is an `ℤG`-lattice.
Catalogue: rt-def-rg-lattice. -/
theorem isLattice_zero : (trivial ℤ ℤˣ (Fin 0 → ℤ)).IsLattice :=
  ⟨Module.Free.of_equiv (asModuleEquiv _).symm, Module.Finite.equiv (asModuleEquiv _).symm⟩

/-- Modulo `3`, the element `-1 ∈ ℤˣ` still acts non-trivially on the reduction of the sign
representation: it sends the class of `1` to the class of `-1 ≠ 1`.
Catalogue: rt-def-reduction-modulo-ideal-lift-lattice. -/
theorem reduction_signRep_three_ne :
    signRep.reduction (Ideal.span {3}) (-1) (Submodule.Quotient.mk 1) ≠
      Submodule.Quotient.mk 1 := by
  intro h
  change (Submodule.Quotient.mk ((-1 : ℤˣ) • (1 : ℤ)) :
    ℤ ⧸ (Ideal.span {(3 : ℤ)} • ⊤ : Submodule ℤ ℤ)) = Submodule.Quotient.mk 1 at h
  rw [Submodule.Quotient.eq,
    Ideal.smul_eq_mul, Ideal.mul_top, Ideal.mem_span_singleton] at h
  norm_num [Units.smul_def] at h

/-- Modulo `2`, the reduction of the sign representation of `ℤˣ` is trivial.
Catalogue: rt-def-reduction-modulo-ideal-lift-lattice. -/
theorem reduction_signRep_two (g : ℤˣ) (x : ℤ ⧸ (Ideal.span {(2 : ℤ)} • ⊤ : Submodule ℤ ℤ)) :
    signRep.reduction (Ideal.span {2}) g x = x := by
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  change Submodule.Quotient.mk (g • y) = Submodule.Quotient.mk y
  rw [Submodule.Quotient.eq,
    Ideal.smul_eq_mul, Ideal.mul_top, Ideal.mem_span_singleton]
  rcases Int.units_eq_one_or g with rfl | rfl
  · exact ⟨0, by simp⟩
  · exact ⟨-y, by simp only [Units.smul_def, Units.val_neg, Units.val_one, neg_one_smul]; ring⟩

/-- The sign lattice of `ℤˣ` is a lift from `ℤ/2` to `ℤ` of the trivial module `ℤ/2`: a lift is
determined by its reduction only up to isomorphism, not as a representation.
Catalogue: rt-def-reduction-modulo-ideal-lift-lattice. -/
theorem signRep_isLiftOf_trivial :
    signRep.IsLiftOf (Ideal.span {2})
      (trivial (ℤ ⧸ Ideal.span {(2 : ℤ)}) ℤˣ
        (ℤ ⧸ (Ideal.span {(2 : ℤ)} • ⊤ : Submodule ℤ ℤ))) :=
  ⟨⟨Module.Free.of_equiv (asModuleEquiv _).symm, Module.Finite.equiv (asModuleEquiv _).symm⟩,
    LinearEquiv.refl _ _, fun g x => reduction_signRep_two g x⟩

/-- Degenerate case: the zero lattice is a lift from `ℤ/2` to `ℤ` of the zero module.
Catalogue: rt-def-reduction-modulo-ideal-lift-lattice. -/
theorem isLiftOf_zero :
    (trivial ℤ ℤˣ (Fin 0 → ℤ)).IsLiftOf (Ideal.span {2})
      (trivial (ℤ ⧸ Ideal.span {(2 : ℤ)}) ℤˣ PUnit) :=
  ⟨isLattice_zero, LinearEquiv.ofSubsingleton _ _, fun _ _ => Subsingleton.elim _ _⟩

/-- `ℤ/2` (not a lattice) is not a lift of its own reduction modulo `2`.
Catalogue: rt-def-reduction-modulo-ideal-lift-lattice. -/
theorem not_isLiftOf_zmod_two :
    ¬ (trivial ℤ ℤˣ (ZMod 2)).IsLiftOf (Ideal.span {2})
      ((trivial ℤ ℤˣ (ZMod 2)).reduction (Ideal.span {2})) :=
  fun h => not_isLattice_zmod_two h.1

/-- The sign lattice of `ℤˣ` is not a lift from `ℤ/3` to `ℤ` of the trivial module `ℤ/3`: the two
reductions are isomorphic as `ℤ/3`-modules, but `-1` acts non-trivially on the first.
Catalogue: rt-def-reduction-modulo-ideal-lift-lattice. -/
theorem not_signRep_isLiftOf_trivial_three :
    ¬ signRep.IsLiftOf (Ideal.span {3})
      (trivial (ℤ ⧸ Ideal.span {(3 : ℤ)}) ℤˣ
        (ℤ ⧸ (Ideal.span {(3 : ℤ)} • ⊤ : Submodule ℤ ℤ))) := by
  rintro ⟨-, e, he⟩
  have h := he (-1) (Submodule.Quotient.mk 1)
  rw [trivial_apply] at h
  have h' := e.injective h
  change (Submodule.Quotient.mk ((-1 : ℤˣ) • (1 : ℤ)) :
    ℤ ⧸ (Ideal.span {(3 : ℤ)} • ⊤ : Submodule ℤ ℤ)) = Submodule.Quotient.mk 1 at h'
  rw [Submodule.Quotient.eq, Ideal.smul_eq_mul, Ideal.mul_top, Ideal.mem_span_singleton] at h'
  norm_num [Units.smul_def] at h'

/-- The trivial `(ℤ/4)G`-module `(ℤ/4)/(2)` has no lift from `ℤ/4` to `ℤ`: for a free `ℤ`-module
`L`, `L/4L ≅ (ℤ/4)^n` is never a module with two elements.
Catalogue: rt-def-reduction-modulo-ideal-lift-lattice. -/
theorem not_isLiftOf_quotFourTwo {L : Type*} [AddCommGroup L] (ρ : Representation ℤ ℤˣ L) :
    ¬ ρ.IsLiftOf (Ideal.span {4}) (trivial (ℤ ⧸ Ideal.span {(4 : ℤ)}) ℤˣ QuotFourTwo) := by
  rintro ⟨⟨⟨⟨ι, b⟩⟩, -⟩, e, -⟩
  have : Module.Free ℤ L := Module.Free.of_basis (R := ℤ) (M := L) b
  have h2V : ∀ v : QuotFourTwo, (2 : ℤ ⧸ Ideal.span {(4 : ℤ)}) • v = 0 := by
    intro v
    obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ v
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, smul_eq_mul]
    exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)
  have h1V : (Submodule.Quotient.mk 1 : QuotFourTwo) ≠ 0 := by
    rw [Ne, Submodule.Quotient.mk_eq_zero, Ideal.mem_span_singleton]
    rintro ⟨c, hc⟩
    obtain ⟨k, rfl⟩ := Ideal.Quotient.mk_surjective c
    rw [← map_ofNat (Ideal.Quotient.mk _) 2, ← map_mul, ← map_one (Ideal.Quotient.mk _),
      Ideal.Quotient.eq, Ideal.mem_span_singleton] at hc
    change (4 : ℤ) ∣ 1 - 2 * k at hc
    omega
  obtain ⟨y, hy⟩ := Submodule.Quotient.mk_surjective _ (e.symm (Submodule.Quotient.mk 1))
  have hx : e (Submodule.Quotient.mk y) = Submodule.Quotient.mk 1 := by rw [hy]; simp
  have h2y : (2 : ℤ) • y ∈ (Ideal.span {(4 : ℤ)} • ⊤ : Submodule ℤ L) := by
    rw [← Submodule.Quotient.mk_eq_zero, ← Module.Quotient.mk_smul_mk,
      ← e.map_eq_zero_iff, e.map_smul, hx, map_ofNat]
    exact h2V _
  rw [Submodule.ideal_span_singleton_smul, Submodule.mem_smul_pointwise_iff_exists] at h2y
  obtain ⟨z, -, hz⟩ := h2y
  have hyz : y = (2 : ℤ) • z := by
    rw [← smul_right_inj (two_ne_zero : (2 : ℤ) ≠ 0), smul_smul, ← hz]
    norm_num
  apply h1V
  rw [← hx, hyz, ← Module.Quotient.mk_smul_mk, e.map_smul, map_ofNat]
  exact h2V _

/-- `ℤ ⊆ ℚ` is a `ℤ`-form of the trivial `ℚG`-module `ℚ`.
Catalogue: rt-def-r-form-module. -/
theorem isFullLattice_int_trivial :
    (trivial ℚ ℚˣ ℚ).IsFullLattice (Submodule.span ℤ {(1 : ℚ)}) := by
  refine ⟨fun g x hx => by simpa using hx, ⟨Submodule.fg_span_singleton 1, ?_⟩⟩
  rw [Submodule.span_span_of_tower]
  exact Submodule.eq_top_iff'.2 fun x => Submodule.mem_span_singleton.2 ⟨x, by simp⟩

/-- `ℤ ⊆ ℚ` is not a full lattice for `ℚˣ` acting by multiplication: it is not stable under `1/2`.
Catalogue: rt-def-r-form-module. -/
theorem not_isFullLattice_int_units :
    ¬ unitsRep.IsFullLattice (Submodule.span ℤ {(1 : ℚ)}) := by
  rintro ⟨hG, -⟩
  have h := hG (Units.mk0 2⁻¹ (by norm_num)) 1 (Submodule.subset_span rfl)
  rw [ofDistribMulAction_apply_apply, Units.smul_def, Units.val_mk0, smul_eq_mul, mul_one,
    Submodule.mem_span_singleton] at h
  obtain ⟨n, hn⟩ := h
  rw [zsmul_eq_mul, mul_one] at hn
  have h2 : ((2 * n : ℤ) : ℚ) = 1 := by push_cast; rw [hn]; norm_num
  have h3 : 2 * n = 1 := by exact_mod_cast h2
  omega

/-- The zero submodule is not a full lattice in the trivial `ℚG`-module `ℚ` (it does not span).
Catalogue: rt-def-r-form-module. -/
theorem not_isFullLattice_bot : ¬ (trivial ℚ ℚˣ ℚ).IsFullLattice (⊥ : Submodule ℤ ℚ) := by
  rintro ⟨-, h⟩
  have h' := h.span_eq_top
  rw [Submodule.bot_coe, Submodule.span_zero_singleton] at h'
  exact bot_ne_top h'

/-- Over a principal ideal domain `R` with field of fractions `F`, a full lattice is free and
finitely generated over `R` (an `RG`-lattice), so it cannot be a torsion module.
Catalogue: rt-def-r-form-module. -/
theorem free_finite_of_isFullLattice {R F G U : Type*} [CommRing R] [IsDomain R]
    [IsPrincipalIdealRing R] [Field F] [Algebra R F] [IsFractionRing R F] [Monoid G]
    [AddCommGroup U] [Module F U] [Module R U] [IsScalarTower R F U]
    {ρ : Representation F G U} {U₀ : Submodule R U} (h : ρ.IsFullLattice U₀) :
    Module.Free R U₀ ∧ Module.Finite R U₀ :=
  have := h.2
  ⟨inferInstance, inferInstance⟩

section Localizations

variable {B : Type*} [CommRing B] (m : Ideal B) {ι : Type*} (H : ι → B)

/-- Every `H_α` becomes a unit in `A♮`.
Catalogue: rt-def-localizations-completed-local-ring. -/
theorem isUnit_rootsInverted (α : ι) :
    IsUnit (algebraMap (AdicCompletion m B) (AdicCompletion.rootsInverted m H)
      (algebraMap B _ (H α))) :=
  IsLocalization.map_units (AdicCompletion.rootsInverted m H)
    ⟨_, Submonoid.subset_closure
      (Set.mem_range_self (f := fun α => algebraMap B (AdicCompletion m B) (H α)) α)⟩

/-- For `α ≠ β`, the inverse of `H_α` lies in `A^β`.
Catalogue: rt-def-localizations-completed-local-ring. -/
theorem exists_inv_mem_rootsInvertedExcept {α β : ι} (h : α ≠ β) :
    ∃ y ∈ AdicCompletion.rootsInvertedExcept m H β,
      y * algebraMap (AdicCompletion m B) (AdicCompletion.rootsInverted m H)
        (algebraMap B _ (H α)) = 1 := by
  obtain ⟨u, hu⟩ := isUnit_rootsInverted m H α
  exact ⟨↑u⁻¹, Algebra.subset_adjoin ⟨α, h, by rw [← hu, Units.inv_mul]⟩,
    by rw [← hu, Units.inv_mul]⟩

/-- With a single positive root `β`, nothing is inverted in `A^β`: it is the image of `A`.
Catalogue: rt-def-localizations-completed-local-ring. -/
theorem rootsInvertedExcept_unit (H : Unit → B) :
    AdicCompletion.rootsInvertedExcept m H () = ⊥ := by
  refine le_bot_iff.1 (Algebra.adjoin_le ?_)
  rintro x ⟨α, hα, -⟩
  exact absurd (Subsingleton.elim α ()) hα

end Localizations

/-- Multiplication by `2` on `ℤ₂` is pro-nilpotent along `(2)` but not nilpotent.
Catalogue: rt-def-pro-nilpotent-endomorphism. -/
theorem isProNilpotent_two_padicInt :
    Module.End.IsProNilpotent (Ideal.span {(2 : ℤ_[2])})
        ((2 : ℤ_[2]) • (1 : Module.End ℤ_[2] ℤ_[2])) ∧
      ¬ IsNilpotent ((2 : ℤ_[2]) • (1 : Module.End ℤ_[2] ℤ_[2])) := by
  refine ⟨fun n => ⟨n, LinearMap.ext fun x => ?_⟩, ?_⟩
  · obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    rw [reduceModIdeal_pow_apply, LinearMap.zero_apply, Submodule.Quotient.mk_eq_zero, smul_pow,
      one_pow, LinearMap.smul_apply, Module.End.one_apply]
    exact Submodule.smul_mem_smul (Ideal.pow_mem_pow (Ideal.mem_span_singleton_self 2) n)
      Submodule.mem_top
  · rintro ⟨k, hk⟩
    have h := congrArg (fun f : Module.End ℤ_[2] ℤ_[2] => f 1) hk
    simp [smul_pow] at h

/-- Degenerate case: every endomorphism is pro-nilpotent along `⊤`, since every neighbourhood
`M/(⊤ⁿ·M)` is the zero module.
Catalogue: rt-def-pro-nilpotent-endomorphism. -/
theorem isProNilpotent_top {A M : Type*} [CommRing A] [AddCommGroup M] [Module A M]
    (f : Module.End A M) : f.IsProNilpotent ⊤ := fun n => by
  have : Subsingleton (M ⧸ ((⊤ : Ideal A) ^ n • ⊤ : Submodule A M)) :=
    Submodule.Quotient.subsingleton_iff.2 (by rw [Ideal.top_pow, Submodule.top_smul])
  exact ⟨1, Subsingleton.elim _ _⟩

/-- The identity of `ℤ` is not pro-nilpotent along `(2)`: it is not nilpotent on `ℤ/2`.
Catalogue: rt-def-pro-nilpotent-endomorphism. -/
theorem not_isProNilpotent_one :
    ¬ Module.End.IsProNilpotent (Ideal.span {(2 : ℤ)}) (1 : Module.End ℤ ℤ) := by
  intro h
  obtain ⟨k, hk⟩ := h 1
  have h' : (LinearMap.reduceModIdeal (Ideal.span {(2 : ℤ)} ^ 1) (1 : Module.End ℤ ℤ) ^ k)
      (Submodule.Quotient.mk 1) = 0 := by rw [hk]; rfl
  rw [reduceModIdeal_pow_apply, one_pow, Module.End.one_apply,
    Submodule.Quotient.mk_eq_zero] at h'
  have h2 : (1 : ℤ) ∈ Ideal.span {2} := by
    simpa only [pow_one, Ideal.smul_eq_mul, Ideal.mul_top] using h'
  rw [Ideal.mem_span_singleton] at h2
  norm_num at h2

/-- `(1 2; 3 4) ⊗ (0 5; 6 7)` in Webb's numbering: block `(p, q)` is `a_pq B`.
Catalogue: rt-con-kronecker-product-matrices. -/
theorem kroneckerFin_example :
    kroneckerFin !![(1 : ℤ), 2; 3, 4] !![(0 : ℤ), 5; 6, 7] =
      !![0, 5, 0, 10; 6, 7, 12, 14; 0, 15, 0, 20; 18, 21, 24, 28] := by
  decide

/-- The numbered Kronecker product is multiplicative: `(AA') ⊗ (BB') = (A ⊗ B)(A' ⊗ B')`, so it
is the matrix of `α ⊗ β` composed as maps.
Catalogue: rt-con-kronecker-product-matrices. -/
theorem kroneckerFin_mul {R : Type*} [CommRing R] {m n : ℕ} (A A' : Matrix (Fin m) (Fin m) R)
    (B B' : Matrix (Fin n) (Fin n) R) :
    kroneckerFin (A * A') (B * B') = kroneckerFin A B * kroneckerFin A' B' := by
  simp only [kroneckerFin, mul_kronecker_mul, reindex_apply, submatrix_mul_equiv]

/-- Degenerate case: the `1 × 1` product over any multiplication is `a * b`, with the entry of the
left factor on the left (Webb's `c_ij = a_pq b_rs`).
Catalogue: rt-con-kronecker-product-matrices. -/
theorem kroneckerFin_one_one {α : Type*} [Mul α] (a b : α) :
    kroneckerFin !![a] !![b] = !![a * b] := by
  refine Matrix.ext fun i j => ?_
  fin_cases i
  fin_cases j
  rfl

/-- `reduction_signRep_three_ne` with the sign representation written out: modulo `3`, `-1` sends
the class of `1` to the class of `-1 ≠ 1`. Catches a reduction that forgets the action.
Catalogue: rt-def-reduction-modulo-ideal-lift-lattice. -/
theorem reduction_ofDistribMulAction_three_ne :
    (ofDistribMulAction ℤ ℤˣ ℤ).reduction (Ideal.span {3}) (-1) (Submodule.Quotient.mk 1) ≠
      Submodule.Quotient.mk 1 :=
  reduction_signRep_three_ne

/-- `not_isFullLattice_int_units` with the representation written out: `ℤ ⊆ ℚ` is not stable under
`ℚˣ` acting by multiplication. Catches a full lattice without `G`-stability.
Catalogue: rt-def-r-form-module. -/
theorem not_isFullLattice_int_ofDistribMulAction :
    ¬ (ofDistribMulAction ℚ ℚˣ ℚ).IsFullLattice (Submodule.span ℤ {(1 : ℚ)}) :=
  not_isFullLattice_int_units

/-- For `B = ℤ`, `m = ⊥` and the single root with `H = 2`, the element `2` is a unit of `A♮`.
Catches an `A♮` in which nothing is inverted.
Catalogue: rt-def-localizations-completed-local-ring. -/
theorem isUnit_rootsInverted_bot_two :
    IsUnit (algebraMap (AdicCompletion (⊥ : Ideal ℤ) ℤ)
      (AdicCompletion.rootsInverted (⊥ : Ideal ℤ) (fun _ : Unit => (2 : ℤ)))
        (algebraMap ℤ _ 2)) :=
  isUnit_rootsInverted _ _ ()

/-- For `B = ℤ`, `m = ⊥` and the single root `β` with `H_β = 2`, the inverse of `H_β` is not in
`A^β`: `2` has no inverse in the image of `A`. Catches an `A^β` that also inverts `H_β`.
Catalogue: rt-def-localizations-completed-local-ring. -/
theorem not_exists_inv_mem_rootsInvertedExcept_bot_two :
    ¬ ∃ y ∈ AdicCompletion.rootsInvertedExcept (⊥ : Ideal ℤ) (fun _ : Unit => (2 : ℤ)) (),
      y * algebraMap (AdicCompletion (⊥ : Ideal ℤ) ℤ)
        (AdicCompletion.rootsInverted (⊥ : Ideal ℤ) (fun _ : Unit => (2 : ℤ)))
          (algebraMap ℤ _ 2) = 1 := by
  rintro ⟨y, hy, h⟩
  rw [rootsInvertedExcept_unit, Algebra.mem_bot] at hy
  obtain ⟨a, rfl⟩ := hy
  rw [← map_mul, ← map_one (algebraMap (AdicCompletion (⊥ : Ideal ℤ) ℤ)
    (AdicCompletion.rootsInverted (⊥ : Ideal ℤ) (fun _ : Unit => (2 : ℤ)))),
    IsLocalization.eq_iff_exists
    (Submonoid.closure (Set.range fun _ : Unit =>
      algebraMap ℤ (AdicCompletion (⊥ : Ideal ℤ) ℤ) 2))] at h
  obtain ⟨⟨c, hc⟩, hc'⟩ := h
  rw [Set.range_const, Submonoid.mem_closure_singleton] at hc
  obtain ⟨n, rfl⟩ := hc
  have h1 := congrArg (AdicCompletion.evalₐ (⊥ : Ideal ℤ) 1) hc'
  obtain ⟨k, hk⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ (⊥ : Ideal ℤ) 1 a)
  simp only [map_mul, map_pow, map_one, AlgHom.commutes, ← hk] at h1
  rw [← map_ofNat (algebraMap ℤ _) 2, Ideal.Quotient.algebraMap_eq, ← map_pow, ← map_mul,
    ← map_mul, ← map_one (Ideal.Quotient.mk _), ← map_mul, Ideal.Quotient.eq, pow_one,
    Ideal.mem_bot, sub_eq_zero] at h1
  simp only [Algebra.algebraMap_self, RingHom.id_apply] at h1
  have h2 : (2 : ℤ) ^ n * (2 * k - 1) = 0 := by linear_combination h1
  rcases mul_eq_zero.1 h2 with h3 | h3
  · exact absurd h3 (pow_ne_zero _ two_ne_zero)
  · omega

end ModularLatticeSanity
