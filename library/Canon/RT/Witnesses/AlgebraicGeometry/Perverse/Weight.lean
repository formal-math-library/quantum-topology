import Canon.AlgebraicGeometry.Perverse.Weight
import Canon.AlgebraicGeometry.Perverse.Weight.Sanity
import Mathlib.Tactic.NormNum.Basic

noncomputable section

namespace RT.Witnesses.AlgebraicGeometry.Perverse.Weight

/-- The Tate twist `Q̄_ℓ(-1)` over `F_4` (`ℂ` for `Q̄_ℓ`, `k = F_2`): the line `ℂ`, degree `2`,
and the geometric Frobenius `F_4` acting by `q^2 = 4`.
See more: Beilinson–Bernstein–Deligne, *Faisceaux pervers*, 5.1.12.
Catalogue: rt-def-weights-h-i-finite-type-morphism-u-y-x. -/
def tateTwistFour : FrobeniusModule (ZMod 2) ℂ :=
  FrobeniusModule.scalar 2 4 (by norm_num)

/-- The restriction to `W(k̄ / F_4)` of the Tate twist over `F_2` is isomorphic to the Tate
twist over `F_4`: the degrees are `1 · 2 = 2`, and the identity of `ℂ` intertwines
`(F_2)^2 = 2 · 2` with `F_4 = 4`.
See more: Beilinson–Bernstein–Deligne, *Faisceaux pervers*, 5.1.12.
Catalogue: rt-def-weights-h-i-finite-type-morphism-u-y-x. -/
def restrictTateTwistIso :
    FrobeniusModule.Iso (FrobeniusModule.tateTwist.restrict 2) tateTwistFour where
  degree_eq := rfl
  toLinearEquiv := LinearEquiv.refl ℂ ℂ
  map_frobenius v := by
    change (FrobeniusModule.tateTwist.frobenius ^ ((2 : ℕ+) : ℕ)) v = (4 : ℂ) • v
    rw [PNat.val_ofNat, pow_two]
    change (2 : ℂ) • (2 : ℂ) • (v : ℂ) = (4 : ℂ) • (v : ℂ)
    rw [smul_smul]
    norm_num

open CategoryTheory _root_.AlgebraicGeometry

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

variable (k : Type u) [Field k] [Fintype k] (E : Type*) [Field E] [CharZero E] [IsAlgClosed E]

/-- The scalar `(q^d)^{-n}`, `q = |k|`, by which the geometric Frobenius `F_{q^d}` acts
on `Q̄_ℓ(n)`. -/
def twistScalar (d : ℕ) (n : ℤ) : Eˣ :=
  Units.mk0 (Fintype.card k : E) (Nat.cast_ne_zero.2 Fintype.card_ne_zero) ^ (-(n * d))

/-- `H^i(Spec F_{q^d} ⊗ k̄, Q̄_ℓ(n))`: the line `E` in degree `i = 0`, on which the
geometric Frobenius `F_{q^d}` acts by `(q^d)^{-n}`, and zero in the other degrees. -/
def twistModule (d : ℕ+) (n i : ℤ) : FrobeniusModule k E where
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

/-- The Tate-twist cohomology over `k` with coefficients in `E`. The formalism is that of
Tate twists `D(X) = {Q̄_ℓ(n)}` (`twistFormalism`); for an `L`-scheme `Y`, `L = F_{q^d}`, the
module is `H^i(Spec L ⊗_L k̄, Q̄_ℓ(n))` of the base point (`twistModule`): `E` in degree `0` with
geometric Frobenius `(q^d)^{-n}`, weight `-2n`. This is `H^i(Y ⊗_L k̄, Q̄_ℓ(n))` for `i = 0` and
`Y` geometrically connected; for other `Y` it is not the `ℓ`-adic cohomology of `Y`. Base change
to `L'` is the restriction to `W(k̄ / L') ⊆ W(k̄ / L)`, of index `[L' : L]`. -/
def twistCohomology : FrobeniusCohomology.{0, 0} k E where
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
  cohomology_iso L _ _ _ _ _ _ _ _ _ K K' φ i :=
    ⟨{ degree_eq := rfl
       toLinearEquiv := LinearEquiv.refl E _
       map_frobenius := fun v ↦ by
         have h : Discrete.as K' = Discrete.as K := Discrete.eq_of_hom φ.hom
         simp only [twistModule]
         rw [h]
         rfl }⟩

/-- The Tate-twist cohomology over `F_2` with coefficients in `ℂ` (standing in for `Q̄_ℓ`):
`D(X) = {Q̄_ℓ(n)}`, and `H^0(Spec F_{2^d} ⊗ k̄, Q̄_ℓ(n)) = ℂ` with geometric Frobenius `2^{-nd}`
(`twistCohomology`).
See more: Beilinson–Bernstein–Deligne, *Faisceaux pervers*, 5.1.11–5.1.12 (the Tate twist
`Q̄_ℓ(1)`, of weight `-2`).
Catalogue: rt-def-weights-h-i-finite-type-morphism-u-y-x. -/
def tate : FrobeniusCohomology.{0, 0} (ZMod 2) ℂ :=
  twistCohomology (ZMod 2) ℂ

def cohomologyTwistIso :
    FrobeniusModule.Iso
      (tate.cohomology (ZMod 2) (𝟙 (Spec (CommRingCat.of (ZMod 2)))) (Discrete.mk (-1 : ℤ)) 0)
      FrobeniusModule.tateTwist where
  degree_eq := PNat.eq (Module.finrank_self (ZMod 2))
  toLinearEquiv := LinearEquiv.funUnique (Fin 1) ℂ ℂ
  map_frobenius v := by
    change LinearEquiv.smulOfUnit (R := ℂ) _ v (0 : Fin 1) = (2 : ℂ) • v (0 : Fin 1)
    simp only [twistScalar, PNat.mk_coe, Module.finrank_self, ZMod.card]
    simp [LinearEquiv.smulOfUnit]
    rfl

/-- Non-degeneracy: `H^0(Spec F_2 ⊗ k̄, Q̄_ℓ(-1))` in `tate` has weights `{2}`. -/
theorem weights_tate :
    (tate.cohomology (ZMod 2) (𝟙 (Spec (CommRingCat.of (ZMod 2)))) (Discrete.mk (-1 : ℤ))
      0).weights = {2} := by
  rw [FrobeniusModule.weights_eq_of_iso cohomologyTwistIso, FrobeniusModule.weights_tateTwist]

end RT.Witnesses.AlgebraicGeometry.Perverse.Weight

