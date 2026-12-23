import Canon.AlgebraicGeometry.Perverse.Purity.EllipticFamily
import Mathlib.AlgebraicGeometry.Sites.ElladicCohomology
import Mathlib.NumberTheory.Padics.PadicNumbers
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.Algebra.Field.ULift
import Mathlib.Tactic.NormNum.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic

namespace RT.Witnesses.AlgebraicGeometry.Perverse.Purity.EllipticFamily

/-- `3` is prime, for `ℓ = 3`. -/
instance fact_prime_three : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩

/-- `ℚ_3`, lifted to `Type 1` (the universe of `EllAdicCohomology`), has characteristic
zero. -/
instance charZero_uliftPadic : CharZero (ULift.{1} ℚ_[3]) :=
  charZero_of_injective_ringHom (ULift.ringEquiv (R := ℚ_[3])).symm.toRingHom.injective

/-- `Q̄_3`, in `Type 1`, has characteristic zero. -/
instance charZero_algebraicClosure : CharZero (AlgebraicClosure (ULift.{1} ℚ_[3])) :=
  charZero_of_injective_algebraMap (algebraMap (ULift.{1} ℚ_[3]) _).injective

open CategoryTheory MonoidalCategory _root_.AlgebraicGeometry

universe u

/-- The Tate-twist formalism on schemes. `D(X) = ℤ` as a discrete monoidal category: the
object `n` is the Tate twist `Q̄_ℓ(n)` of the constant sheaf, `Q̄_ℓ(a) ⊗ Q̄_ℓ(b) = Q̄_ℓ(a + b)`,
and every inverse image `f^*` sends `Q̄_ℓ(n)` to `Q̄_ℓ(n)`. -/
def twistFormalism : PullbackTensorFormalism.{0, 0} Scheme.{u} where
  sheaves := LocallyDiscrete.mkPseudofunctor
    (fun _ ↦ Cat.of (Discrete ℤ))
    (fun _ ↦ (Discrete.addMonoidalFunctor (AddMonoidHom.id ℤ)).toCatHom)
    (fun _ ↦ Cat.Hom.isoMk (Discrete.natIso fun _ ↦ Iso.refl _))
    (fun _ _ ↦ Cat.Hom.isoMk (Discrete.natIso fun _ ↦ Iso.refl _))
    (by intros; ext; rfl)
    (by intros; ext; rfl)
    (by intros; ext; rfl)
  monoidal := fun _ ↦ Discrete.addMonoidal ℤ
  inverseImageMonoidal := fun _ ↦ Discrete.addMonoidalFunctorMonoidal (AddMonoidHom.id ℤ)

variable (k : Type u) [Field k] [Fintype k] (E : Type) [Field E] [CharZero E] [IsAlgClosed E]

/-- The scalar `(q^d)^{-n}`, `q = |k|`, by which the geometric Frobenius `F_{q^d}` acts
on `Q̄_ℓ(n)`. -/
noncomputable def twistScalar (d : ℕ) (n : ℤ) : Eˣ :=
  Units.mk0 (Fintype.card k : E) (Nat.cast_ne_zero.2 Fintype.card_ne_zero) ^ (-(n * d))

/-- `H^i_c = H^i` of `Spec F_{q^d} ⊗ k̄` with coefficients `Q̄_ℓ(n)`: the line `E` in
degree `i = 0`, on which the geometric Frobenius `F_{q^d}` acts by `(q^d)^{-n}`, and zero in the
other degrees. -/
noncomputable def twistModule (d : ℕ+) (n i : ℤ) : FrobeniusModule k E where
  V := Fin (if i = 0 then 1 else 0) → E
  degree := d
  frobenius := LinearEquiv.smulOfUnit (twistScalar k E d n)

omit [IsAlgClosed E] in
/-- `((q^d)^{-n})^m = (q^{dm})^{-n}`. -/
theorem twistScalar_pow (d m : ℕ) (n : ℤ) :
    twistScalar k E d n ^ m = twistScalar k E (d * m) n := by
  rw [twistScalar, twistScalar, ← zpow_natCast, ← zpow_mul]
  push_cast
  ring_nf

omit [CharZero E] [IsAlgClosed E] in
/-- Powers of multiplication by a unit. -/
theorem smulOfUnit_pow {V : Type*} [AddCommGroup V] [Module E V] (a : Eˣ) (m : ℕ) :
    (LinearEquiv.smulOfUnit a : V ≃ₗ[E] V) ^ m = LinearEquiv.smulOfUnit (a ^ m) := by
  induction m with
  | zero => ext v; simp [LinearEquiv.smulOfUnit]
  | succ m ih =>
    ext v
    rw [pow_succ, LinearEquiv.mul_apply, ih, pow_succ]
    simp [LinearEquiv.smulOfUnit, mul_smul]

/-- Equal twists give the identity isomorphism of `twistModule`. -/
noncomputable def twistModuleIso (d : ℕ+) {n n' : ℤ} (h : n = n') (i : ℤ) :
    FrobeniusModule.Iso (twistModule k E d n i) (twistModule k E d n' i) := by
  subst h
  exact ⟨rfl, LinearEquiv.refl E _, fun _ ↦ rfl⟩

/-- `Sym^m Q̄_ℓ(n) = Q̄_ℓ(mn)`, the `m`-th symmetric power of a rank-one object being its
`m`-th tensor power. -/
def twistSymmetricPower (m : ℕ) : Discrete ℤ ⥤ Discrete ℤ :=
  Discrete.functor fun n ↦ Discrete.mk ((m : ℤ) * n)

/-- The Tate-twist cohomology over `k` with coefficients in `E`.
The formalism is that of Tate twists `D(X) = {Q̄_ℓ(n)}` (`twistFormalism`). For an `L`-scheme `Y`,
`L = F_{q^d}`, `H^i` is that of the base point `Spec L` (`twistModule`). This is
`H^i(Y ⊗_L k̄, Q̄_ℓ(n))` for `i = 0` and `Y` proper and geometrically connected; for other `Y` it is
not the `ℓ`-adic cohomology of `Y`. Base change to `L'` is the restriction to
`W(k̄ / L') ⊆ W(k̄ / L)`, of index `[L' : L]`.
It does not extend to a `FrobeniusCohomologyWithCompactSupport`: the stalks of `R^i f_* K` are the
`H^i` of the fibres, which vanish here for `i ≠ 0`, and no Tate twist has zero stalks. -/
noncomputable def twistCohomology : FrobeniusCohomology.{0, 0} k E where
  formalism := twistFormalism
  cohomology L _ _ _ _ _ K i :=
    twistModule k E ⟨Module.finrank k L, Module.finrank_pos⟩ (Discrete.as K) i
  degree_cohomology _ _ _ _ _ _ _ _ := rfl
  cohomology_baseChange L L' _ _ _ _ _ _ _ _ _ _ K _ :=
    ⟨⟨Module.finrank L L', Module.finrank_pos⟩,
      ⟨{ degree_eq := PNat.eq (Module.finrank_mul_finrank k L L').symm
         toLinearEquiv := LinearEquiv.refl E _
         map_frobenius := fun v ↦ by
           simp only [twistModule, FrobeniusModule.restrict,
             smulOfUnit_pow, twistScalar_pow, PNat.mk_coe, Module.finrank_mul_finrank]
           rfl }⟩⟩
  cohomology_iso L _ _ _ _ _ _ _ _ _ K _ φ i :=
    ⟨twistModuleIso k E _ (Discrete.eq_of_hom φ.hom).symm i⟩

/-- The Tate-twist cohomology over `F_2`, with coefficients in `ℂ` (standing in for `Q̄_ℓ`):
`D(X) = {Q̄_ℓ(n)}`, and `H^0(Spec F_{2^d} ⊗ k̄, Q̄_ℓ(n)) = ℂ` with geometric Frobenius `2^{-nd}`
(`twistCohomology`). It is a model of the `FrobeniusCohomology` that underlies a
`FrobeniusCohomologyWithCompactSupport`, not of the latter. Not the `ℓ`-adic cohomology of a
general scheme.
See more: Deligne, *La conjecture de Weil. II*, (1.2.4) (the Tate twist `Q̄_ℓ(1)`).
Catalogue: rt-con-group-k-image-k-th-symmetric-power-cohomology-map-family-ell. -/
noncomputable def tateCohomology : FrobeniusCohomology.{0, 0} (ZMod 2) ℂ :=
  twistCohomology (ZMod 2) ℂ

/-- Non-degeneracy: `H^0(Spec F_2 ⊗ k̄, Q̄_ℓ(-1))` in `tateCohomology` is a line on which the
geometric Frobenius `F_2` acts by `2` (weight `2`). -/
theorem tateCohomology_cohomology :
    Module.finrank ℂ (tateCohomology.cohomology (ZMod 2)
      (𝟙 (Spec (CommRingCat.of (ZMod 2)))) (Discrete.mk (-1 : ℤ)) 0).V = 1 ∧
    (∀ v, (tateCohomology.cohomology (ZMod 2) (𝟙 (Spec (CommRingCat.of (ZMod 2))))
      (Discrete.mk (-1 : ℤ)) 0).frobenius v = (2 : ℂ) • v) := by
  refine ⟨?_, fun v ↦ ?_⟩
  · change Module.finrank ℂ (Fin (if (0 : ℤ) = 0 then 1 else 0) → ℂ) = 1
    simp
  · funext j
    change (twistScalar (ZMod 2) ℂ (Module.finrank (ZMod 2) (ZMod 2)) (-1) : ℂ) • v j =
      (2 : ℂ) • v j
    simp [twistScalar, Module.finrank_self, ZMod.card]

end RT.Witnesses.AlgebraicGeometry.Perverse.Purity.EllipticFamily

