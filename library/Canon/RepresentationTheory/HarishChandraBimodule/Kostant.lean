import Canon.Algebra.Lie.UniversalEnveloping.PBW
import Canon.Published3.Hopf.InvariantDerivation
import Canon.RingTheory.HopfAlgebra.Drinfeld.Basic
import Canon.RingTheory.HopfAlgebra.PointDerivation
import Mathlib.Algebra.Lie.Character
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.RingTheory.Polynomial.Opposites
import Mathlib.Tactic.NoncommRing

universe u v w

open Polynomial

attribute [local instance 100] LieRing.ofAssociativeRing

noncomputable section

namespace UniversalEnvelopingAlgebra

variable (R : Type u) {L : Type v} [CommRing R] [LieRing L] [LieAlgebra R L]

set_option hygiene false in local notation "Uℏ" => ↥(reesAlgebra R L)

namespace reesAlgebra

variable (L) in
/-- The central element `ℏ = X` of the graded enveloping algebra `Uℏ`.
See more: Bezrukavnikov–Finkelberg, Equivariant Satake category and Kostant–Whittaker reduction,
§2.2 (p. 4).
Catalogue: rt-con-de-symmetrized-kostant-functor-via-universal-verma-module. -/
def hbar : Uℏ :=
  ⟨X, show ∀ n, _ from fun n => by
    rw [coeff_X]
    split_ifs with h
    · subst h; rw [pow_one]; exact Submodule.mem_sup_left (Submodule.mem_one.2 ⟨1, map_one _⟩)
    · exact zero_mem _⟩

/-- The generator `x̃ = x ℏ ∈ Uℏ` of `x ∈ g`; `x̃ ỹ - ỹ x̃ = ℏ ⁅x, y⁆~`.
See more: Bezrukavnikov–Finkelberg, Equivariant Satake category and Kostant–Whittaker reduction,
§2.2 (p. 4).
Catalogue: rt-con-de-symmetrized-kostant-functor-via-universal-verma-module. -/
def gen (x : L) : Uℏ :=
  ⟨C (ι R x) * X, show ∀ n, _ from fun n => by
    rw [coeff_C_mul_X]
    split_ifs with h
    · subst h; rw [pow_one]; exact Submodule.mem_sup_right (LinearMap.mem_range_self _ x)
    · exact zero_mem _⟩

variable (L) in
/-- The antipode `S : Uℏ → Uℏᵐᵒᵖ` (`x̃ ↦ -x̃`, `ℏ ↦ ℏ`): the coefficientwise extension to `U[ℏ]`
of the antipode `lift R (antipodeLieHom R L)` of `U` (`ι x ↦ op (-ι x)`), restricted to `Uℏ`
(it preserves the PBW filtration).
See more: Bezrukavnikov–Finkelberg, Equivariant Satake category and Kostant–Whittaker reduction,
§4.2 (p. 15).
Catalogue: rt-con-de-symmetrized-kostant-functor-via-universal-verma-module. -/
def antipode : Uℏ →ₐ[R] Uℏᵐᵒᵖ :=
  let σ := lift R (antipodeLieHom R L)
  let S : (UniversalEnvelopingAlgebra R L)[X] →+* (UniversalEnvelopingAlgebra R L)[X]ᵐᵒᵖ :=
    (opRingEquiv _).symm.toRingHom.comp (mapRingHom σ.toRingHom)
  let F : Submodule R (UniversalEnvelopingAlgebra R L) :=
    1 ⊔ LinearMap.range (ι R (L := L)).toLinearMap
  have hF1 : ∀ u ∈ F, (σ u).unop ∈ F := fun u hu => by
    obtain ⟨a, ha, b, ⟨y, rfl⟩, rfl⟩ := Submodule.mem_sup.1 hu
    obtain ⟨r, rfl⟩ := Submodule.mem_one.1 ha
    rw [map_add, MulOpposite.unop_add, AlgHom.commutes]
    refine add_mem (Submodule.mem_sup_left (Submodule.mem_one.2 ⟨r, rfl⟩))
      (Submodule.mem_sup_right ⟨-y, ?_⟩)
    show ι R (-y) = (σ (ι R y)).unop
    rw [lift_ι_apply, map_neg]
    rfl
  have hF : ∀ n, ∀ u ∈ F ^ n, (σ u).unop ∈ F ^ n := fun n => by
    induction n with
    | zero =>
      intro u hu
      rw [pow_zero] at hu ⊢
      obtain ⟨r, rfl⟩ := Submodule.mem_one.1 hu
      rw [AlgHom.commutes]
      exact Submodule.mem_one.2 ⟨r, rfl⟩
    | succ n ih =>
      intro u hu
      rw [pow_succ] at hu
      rw [pow_succ']
      refine Submodule.mul_induction_on hu (fun a ha b hb => ?_) (fun a b ha hb => ?_)
      · rw [map_mul, MulOpposite.unop_mul]
        exact Submodule.mul_mem_mul (hF1 b hb) (ih a ha)
      · rw [map_add, MulOpposite.unop_add]
        exact add_mem ha hb
  have hS : ∀ p n, (S p).unop.coeff n = (σ (p.coeff n)).unop := fun p n => by
    have e := coeff_opRingEquiv ((opRingEquiv _).symm (p.map σ.toRingHom)) n
    rw [RingEquiv.apply_symm_apply, coeff_map] at e
    exact (congrArg MulOpposite.unop e).symm
  { toFun := fun p => MulOpposite.op ⟨(S p).unop, fun n => hS p n ▸ hF n _ (p.2 n)⟩
    map_one' := MulOpposite.unop_injective <| Subtype.ext <|
      show (S 1).unop = 1 by rw [map_one, MulOpposite.unop_one]
    map_mul' := fun p q => MulOpposite.unop_injective <| Subtype.ext <|
      show (S (p * q)).unop = (S q).unop * (S p).unop by rw [map_mul, MulOpposite.unop_mul]
    map_zero' := MulOpposite.unop_injective <| Subtype.ext <|
      show (S 0).unop = 0 by rw [map_zero, MulOpposite.unop_zero]
    map_add' := fun p q => MulOpposite.unop_injective <| Subtype.ext <|
      show (S (p + q)).unop = (S p).unop + (S q).unop by rw [map_add, MulOpposite.unop_add]
    commutes' := fun r => MulOpposite.unop_injective <| Subtype.ext <|
      show (S (C (algebraMap R _ r))).unop = C (algebraMap R _ r) by
        rw [RingHom.comp_apply, coe_mapRingHom, map_C, RingEquiv.toRingHom_eq_coe,
          RingEquiv.coe_toRingHom, opRingEquiv_symm_C, MulOpposite.unop_op]
        exact congrArg (fun u => C (MulOpposite.unop u)) (σ.commutes r) }

end reesAlgebra

open reesAlgebra

variable {R}

/-- The universal Verma module `Mℏ(−ρ) = Uℏ ⊗_{Uℏ(b̌)} k[ℏ][ť](−ρ)` as a left `Uℏ`-module,
`Uℏ / Uℏ ñ` (`𝔫 = ň`); its `O(ť*)`-structure, which carries `ρ`, is
`UniversalVerma.cartanAction`.
See more: Bezrukavnikov–Finkelberg, Equivariant Satake category and Kostant–Whittaker reduction,
§4.2 (p. 15).
Catalogue: rt-con-de-symmetrized-kostant-functor-via-universal-verma-module. -/
abbrev UniversalVerma (𝔫 : LieSubalgebra R L) : Type (max u v) :=
  Uℏ ⧸ Submodule.span Uℏ (gen R '' (𝔫 : Set L))

/-- The `O(ť* × A¹) = Uℏ(ť)`-action on `Mℏ(−ρ)` (`ť` abelian, the source's Cartan): `t` acts
by right multiplication by `t̃ + ℏρ(t)`.
See more: Bezrukavnikov–Finkelberg, Equivariant Satake category and Kostant–Whittaker reduction,
§4.2 (p. 15).
Catalogue: rt-con-de-symmetrized-kostant-functor-via-universal-verma-module. -/
def UniversalVerma.cartanAction (𝔫 𝔱 : LieSubalgebra R L) [IsLieAbelian 𝔱]
    (h : ∀ t ∈ 𝔱, ∀ x ∈ 𝔫, ⁅t, x⁆ ∈ 𝔫) (ρ : 𝔱 →ₗ[R] R) (t : 𝔱) :
    UniversalVerma 𝔫 →ₗ[Uℏ] UniversalVerma 𝔫 :=
  Submodule.mapQ _ _ (LinearMap.toSpanSingleton Uℏ Uℏ (gen R (t : L) + ρ t • hbar R L)) <| by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨x, hx, rfl⟩
    have key : ∀ a b : L, gen R a * gen R b = gen R b * gen R a + gen R ⁅a, b⁆ * hbar R L := by
      intro a b
      have hX : ∀ p q : (UniversalEnvelopingAlgebra R L)[X], p * X * (q * X) = p * q * X * X :=
        fun p q => by rw [mul_assoc p X, ← mul_assoc X q X, X_mul, ← mul_assoc, ← mul_assoc]
      refine Subtype.ext (?_ : C (ι R a) * X * (C (ι R b) * X) = _)
      show _ = C (ι R b) * X * (C (ι R a) * X) + C (ι R ⁅a, b⁆) * X * X
      rw [hX, hX, LieHom.map_lie, LieRing.of_associative_ring_bracket, C_sub, C_mul, C_mul]
      noncomm_ring
    have hcomm : ∀ g : Uℏ, hbar R L * g = g * hbar R L := fun g => Subtype.ext X_mul
    have e : gen R x * (gen R (t : L) + ρ t • hbar R L) =
        (gen R (t : L) + ρ t • hbar R L) * gen R x - hbar R L * gen R ⁅(t : L), x⁆ := by
      rw [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, key t x, hcomm (gen R x), hcomm]
      abel
    rw [SetLike.mem_coe, Submodule.mem_comap, LinearMap.toSpanSingleton_apply, smul_eq_mul, e]
    exact sub_mem (Submodule.smul_mem _ _ (Submodule.subset_span ⟨x, hx, rfl⟩))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, h t t.2 x hx, rfl⟩))

variable (M : Type w) [AddCommGroup M] [Module R M] [Module Uℏ M] [Module Uℏᵐᵒᵖ M]
  [IsScalarTower R Uℏ M] [IsScalarTower R Uℏᵐᵒᵖ M] [SMulCommClass Uℏ Uℏᵐᵒᵖ M]

/-- The relations of `κℏ(M)`: `x̃ m` (`x ∈ ň`) and `m ỹ + ψ(y) m` (`y ∈ ň⁻ = 𝔫'`:
`ỹ₂ m = ψ(y) m`).
See more: Bezrukavnikov–Finkelberg, Equivariant Satake category and Kostant–Whittaker reduction,
§4.2 (p. 15).
Catalogue: rt-con-de-symmetrized-kostant-functor-via-universal-verma-module. -/
def desymmetrizedKostantRelations (𝔫 𝔫' : LieSubalgebra R L) (ψ : LieAlgebra.LieCharacter R 𝔫') :
    Submodule R M :=
  Submodule.span R ({m | ∃ x ∈ 𝔫, ∃ m' : M, m = gen R x • m'} ∪
    {m | ∃ (y : 𝔫') (m' : M), m = MulOpposite.op (gen R (y : L)) • m' + ψ y • m'})

/-- The de-symmetrized Kostant functor `κℏ(M) = Mℏ(−ρ) ⊗_{Uℏ} M ⊗_{Uℏ(ň⁻)²} ψ` of a bimodule,
`M / (ñ M + {m ỹ + ψ(y) m})`, an `O(ť* × ť*/W × A¹)`-module by
`DesymmetrizedKostant.cartanAction` and `DesymmetrizedKostant.centerAction`.
See more: Bezrukavnikov–Finkelberg, Equivariant Satake category and Kostant–Whittaker reduction,
§4.2 (p. 15).
Catalogue: rt-con-de-symmetrized-kostant-functor-via-universal-verma-module. -/
abbrev DesymmetrizedKostant (𝔫 𝔫' : LieSubalgebra R L) (ψ : LieAlgebra.LieCharacter R 𝔫') :
    Type w :=
  M ⧸ desymmetrizedKostantRelations M 𝔫 𝔫' ψ

/-- The `O(ť* × A¹) = Uℏ(ť)`-action on `κℏ(M)` through `Mℏ(−ρ)` (`ť` abelian): `t` acts by
`-t̃ + ℏρ(t) = S(t̃ + ℏρ(t))`, the right action `UniversalVerma.cartanAction` of `t` on `Mℏ(−ρ)`
transported through `[u] ⊗ m ↦ [S(u) m]` (`S = reesAlgebra.antipode`).
See more: Bezrukavnikov–Finkelberg, Equivariant Satake category and Kostant–Whittaker reduction,
§4.2 (p. 15).
Catalogue: rt-con-de-symmetrized-kostant-functor-via-universal-verma-module. -/
def DesymmetrizedKostant.cartanAction (𝔫 𝔱 𝔫' : LieSubalgebra R L) [IsLieAbelian 𝔱]
    (ψ : LieAlgebra.LieCharacter R 𝔫') (h : ∀ t ∈ 𝔱, ∀ x ∈ 𝔫, ⁅t, x⁆ ∈ 𝔫) (ρ : 𝔱 →ₗ[R] R)
    (t : 𝔱) : DesymmetrizedKostant M 𝔫 𝔫' ψ →ₗ[R] DesymmetrizedKostant M 𝔫 𝔫' ψ :=
  Submodule.mapQ _ _ (DistribSMul.toLinearMap R M (-gen R (t : L) + ρ t • hbar R L)) <| by
    refine Submodule.span_le.2 ?_
    rintro _ (⟨x, hx, m, rfl⟩ | ⟨y, m, rfl⟩) <;>
      rw [SetLike.mem_coe, Submodule.mem_comap, DistribSMul.toLinearMap_apply]
    · have key : ∀ a b : L, gen R a * gen R b = gen R b * gen R a + gen R ⁅a, b⁆ * hbar R L := by
        intro a b
        have hX : ∀ p q : (UniversalEnvelopingAlgebra R L)[X], p * X * (q * X) = p * q * X * X :=
          fun p q => by rw [mul_assoc p X, ← mul_assoc X q X, X_mul, ← mul_assoc, ← mul_assoc]
        refine Subtype.ext (?_ : C (ι R a) * X * (C (ι R b) * X) = _)
        show _ = C (ι R b) * X * (C (ι R a) * X) + C (ι R ⁅a, b⁆) * X * X
        rw [hX, hX, LieHom.map_lie, LieRing.of_associative_ring_bracket, C_sub, C_mul, C_mul]
        noncomm_ring
      have hcomm : ∀ g : Uℏ, hbar R L * g = g * hbar R L := fun g => Subtype.ext X_mul
      have e : (-gen R (t : L) + ρ t • hbar R L) * gen R x =
          gen R x * (-gen R (t : L) + ρ t • hbar R L) - gen R ⁅(t : L), x⁆ * hbar R L := by
        have hn : ∀ a b : Uℏ, -a * b = -(a * b) := fun a b => neg_mul a b
        have hn' : ∀ a b : Uℏ, a * -b = -(a * b) := fun a b => mul_neg a b
        rw [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, hcomm (gen R x), hn, hn', key t x]
        abel
      rw [smul_smul, e, sub_smul, mul_smul, mul_smul]
      exact sub_mem (Submodule.subset_span (Or.inl ⟨x, hx, _, rfl⟩))
        (Submodule.subset_span (Or.inl ⟨_, h t t.2 x hx, _, rfl⟩))
    · rw [smul_add, smul_comm _ (MulOpposite.op _), smul_comm _ (ψ y)]
      exact Submodule.subset_span (Or.inr ⟨y, _, rfl⟩)

/-- The `O(ť*/W × A¹) = Z(Uℏ)`-action on `κℏ(M)` through the centre of the second copy: `z` acts
by `m ↦ m S(z)` (`S = reesAlgebra.antipode`).
See more: Bezrukavnikov–Finkelberg, Equivariant Satake category and Kostant–Whittaker reduction,
§4.2 (p. 15).
Catalogue: rt-con-de-symmetrized-kostant-functor-via-universal-verma-module. -/
def DesymmetrizedKostant.centerAction (𝔫 𝔫' : LieSubalgebra R L)
    (ψ : LieAlgebra.LieCharacter R 𝔫') (z : Subalgebra.center R Uℏ) :
    DesymmetrizedKostant M 𝔫 𝔫' ψ →ₗ[R] DesymmetrizedKostant M 𝔫 𝔫' ψ :=
  Submodule.mapQ _ _ (DistribSMul.toLinearMap R M (reesAlgebra.antipode R L (z : Uℏ))) <| by
    have hS : ∀ y : L, reesAlgebra.antipode R L (gen R y) = MulOpposite.op (-gen R y) :=
      fun y => MulOpposite.unop_injective <| Subtype.ext <| by
        have e : ((opRingEquiv _).symm ((C (ι R y) * X).map
            (lift R (antipodeLieHom R L)).toRingHom)).unop = -(C (ι R y) * X) := by
          rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X, map_mul, opRingEquiv_symm_C,
            opRingEquiv_symm_X, ← MulOpposite.op_mul, MulOpposite.unop_op, AlgHom.toRingHom_eq_coe,
            AlgHom.coe_toRingHom, lift_ι_apply, ← X_mul, ← mul_neg, ← C_neg]
          rfl
        rw [MulOpposite.unop_op, NegMemClass.coe_neg]
        exact e
    have hc : ∀ y : L, reesAlgebra.antipode R L (z : Uℏ) * MulOpposite.op (gen R y) =
        MulOpposite.op (gen R y) * reesAlgebra.antipode R L (z : Uℏ) := fun y => by
      have e := congrArg (reesAlgebra.antipode R L) (Subalgebra.mem_center_iff.1 z.2 (gen R y))
      rw [map_mul, map_mul, hS, MulOpposite.op_neg] at e
      have hn : ∀ a b : Uℏᵐᵒᵖ, -a * b = -(a * b) := fun a b => neg_mul a b
      have hn' : ∀ a b : Uℏᵐᵒᵖ, a * -b = -(a * b) := fun a b => mul_neg a b
      rw [hn, hn', neg_inj] at e
      exact e.symm
    refine Submodule.span_le.2 ?_
    rintro _ (⟨x, hx, m, rfl⟩ | ⟨y, m, rfl⟩) <;>
      rw [SetLike.mem_coe, Submodule.mem_comap, DistribSMul.toLinearMap_apply]
    · rw [← smul_comm (gen R x) (reesAlgebra.antipode R L (z : Uℏ)) m]
      exact Submodule.subset_span (Or.inl ⟨x, hx, _, rfl⟩)
    · rw [smul_add, smul_smul (reesAlgebra.antipode R L (z : Uℏ)), hc, ← smul_smul,
        smul_comm _ (ψ y)]
      exact Submodule.subset_span (Or.inr ⟨y, _, rfl⟩)

variable (R L) in
/-- The algebra `Dℏ` of `ℏ`-differential operators on an affine group `G` with the Lie algebra `L`,
with its two commuting HC structures. `O` is the algebra of functions on `G`. The field `residual`
sends `x̃` to `ℏ` times the left-invariant vector field of `x`, and `reduced` sends it to `ℏ` times
the right-invariant one, the derivative of the left translations `f ↦ f(g⁻¹ -)`. Every operator is
a unique combination of products of functions and elements of the second copy of `Uℏ`, that is
`Dℏ = O ⊗ Uℏ`. The locally finite action `ad` is the derivative of the left translations.
See more: Bezrukavnikov–Finkelberg, Equivariant Satake category and Kostant–Whittaker reduction,
p. 25, prose.
Catalogue: rt-con-algebra-ind-object-k. -/
structure HbarDiffOperators where
  /-- The functions on the group. -/
  O : Type w
  [commRing : CommRing O]
  [hopfAlgebra : HopfAlgebra R O]
  /-- The Lie algebra of the group is `L`. -/
  lie : L ≃ₗ⁅R⁆ HopfAlgebra.PointDerivation R O
  /-- The algebra `Dℏ`. -/
  D : Type w
  [ring : Ring D]
  [algebra : Algebra R D]
  /-- The functions are the operators of order zero. -/
  functions : O →ₐ[R] D
  /-- The HC structure through which `κℏ` is computed. -/
  reduced : Uℏ →ₐ[R] D
  /-- The HC structure retained by `K`. -/
  residual : Uℏ →ₐ[R] D
  commute : ∀ a b, Commute (reduced a) (residual b)
  reduced_hbar : reduced (hbar R L) = residual (hbar R L)
  hbar_central : ∀ a, Commute (residual (hbar R L)) a
  residual_functions : ∀ x f, residual (gen R x) * functions f - functions f * residual (gen R x) =
    residual (hbar R L) * functions (Published3.invariantDerivation R O (lie x) f)
  bijective_functions_residual : Function.Bijective
    (TensorProduct.lift ((LinearMap.mul R D).compl₁₂ functions.toLinearMap residual.toLinearMap))
  reduced_gen_mem : ∀ x,
    reduced (gen R x) ∈ Submodule.span R {d | ∃ f y, d = functions f * residual (gen R y)}
  /-- The infinitesimal action of the group by left translations. -/
  ad : L →ₗ⁅R⁆ Module.End R D
  ad_mul : ∀ x a b, ad x (a * b) = ad x a * b + a * ad x b
  ad_functions : ∀ x f, ad x (functions f) = functions (HopfAlgebra.antipode R
    (Published3.invariantDerivation R O (lie x) (HopfAlgebra.antipode R f)))
  ad_reduced : ∀ x y, ad x (reduced (gen R y)) = reduced (gen R ⁅x, y⁆)
  ad_residual : ∀ x b, ad x (residual b) = 0
  hbar_ad : ∀ x a, reduced (hbar R L) * ad x a = reduced (gen R x) * a - a * reduced (gen R x)
  locallyFinite : ∀ a : D, ∃ V : Submodule R D, a ∈ V ∧ Module.Finite R V ∧ ∀ x, ∀ v ∈ V, ad x v ∈ V

namespace HbarDiffOperators

variable (Dh : HbarDiffOperators.{_, _, w} R L)

instance : CommRing Dh.O := Dh.commRing

instance : HopfAlgebra R Dh.O := Dh.hopfAlgebra

instance : Ring Dh.D := Dh.ring

instance : Algebra R Dh.D := Dh.algebra

/-- The infinitesimal `Ǧ`-action `dρ'` of the residual HC structure of `Dℏ` (for `Ǧ`: the other
family of invariant fields), mirroring `ad`: derivations fixing the reduced copy, commuting with
`dρ`, with `ℏ dρ'(x) = [residual x̃, −]`, locally finite.
See more: Bezrukavnikov–Finkelberg, Equivariant Satake category and Kostant–Whittaker reduction,
p. 25, prose.
Catalogue: rt-con-algebra-ind-object-k. -/
structure ResidualAd where
  /-- The action `dρ'`. -/
  toLieHom : L →ₗ⁅R⁆ Module.End R Dh.D
  map_mul : ∀ x a b, toLieHom x (a * b) = toLieHom x a * b + a * toLieHom x b
  map_residual : ∀ x y, toLieHom x (Dh.residual (gen R y)) = Dh.residual (gen R ⁅x, y⁆)
  map_reduced : ∀ x b, toLieHom x (Dh.reduced b) = 0
  commute_ad : ∀ x y a, toLieHom x (Dh.ad y a) = Dh.ad y (toLieHom x a)
  hbar_mul : ∀ x a, Dh.residual (hbar R L) * toLieHom x a =
    Dh.residual (gen R x) * a - a * Dh.residual (gen R x)
  locallyFinite : ∀ a : Dh.D, ∃ V : Submodule R Dh.D, a ∈ V ∧ Module.Finite R V ∧
    ∀ x, ∀ v ∈ V, toLieHom x v ∈ V

/-- The relations `a ỹ - ψ(y) a` of `Dℏ ⊗_{Uℏ(ň⁻)₂} (−ψ)` (second copy: `ỹ₂ a = -a ỹ`).
See more: Bezrukavnikov–Finkelberg, Equivariant Satake category and Kostant–Whittaker reduction,
p. 25, prose.
Catalogue: rt-con-algebra-ind-object-k. -/
def whittakerRelations (𝔫' : LieSubalgebra R L) (ψ : LieAlgebra.LieCharacter R 𝔫') :
    Submodule R Dh.D :=
  Submodule.span R {a | ∃ (y : 𝔫') (b : Dh.D), a = b * Dh.reduced (gen R (y : L)) - ψ y • b}

/-- The action of `y ∈ ň⁻` on the coinvariants `Dℏ ⊗_{Uℏ(ň⁻)₂} (−ψ)` induced by `dρ(y)`.
See more: Bezrukavnikov–Finkelberg, Equivariant Satake category and Kostant–Whittaker reduction,
p. 25, prose.
Catalogue: rt-con-algebra-ind-object-k. -/
def adCoinvariants (𝔫' : LieSubalgebra R L) (ψ : LieAlgebra.LieCharacter R 𝔫') (y : 𝔫') :
    (Dh.D ⧸ Dh.whittakerRelations 𝔫' ψ) →ₗ[R] Dh.D ⧸ Dh.whittakerRelations 𝔫' ψ :=
  Submodule.mapQ _ _ (Dh.ad (y : L)) <| by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨y', b, rfl⟩
    have e : Dh.ad (y : L) (b * Dh.reduced (gen R (y' : L)) - ψ y' • b) =
        (Dh.ad y b * Dh.reduced (gen R (y' : L)) - ψ y' • Dh.ad y b) +
          (b * Dh.reduced (gen R ((⁅y, y'⁆ : 𝔫') : L)) - ψ ⁅y, y'⁆ • b) := by
      rw [map_sub, map_smul, Dh.ad_mul, Dh.ad_reduced, LieAlgebra.lieCharacter_apply_lie,
        zero_smul, sub_zero, LieSubalgebra.coe_bracket]
      abel
    rw [SetLike.mem_coe, Submodule.mem_comap, e]
    exact add_mem (Submodule.subset_span ⟨y', _, rfl⟩) (Submodule.subset_span ⟨_, _, rfl⟩)

/-- The `R`-submodule `K = κℏ(Dℏ) = (Dℏ ⊗_{Uℏ(ň⁻)₂} (−ψ))^{Ň⁻}` of the coinvariants, the
`Ň⁻`-invariants being the kernel of `dρ(ň⁻)`: the carrier of `K`, whose multiplication, unit,
residual bimodule structure and residual `Ǧ`-action are `kostantMul`, `kostantUnit`,
`residualModule`, `residualModuleOp` and `kostantResidualAd`.
See more: Bezrukavnikov–Finkelberg, Equivariant Satake category and Kostant–Whittaker reduction,
p. 25, prose.
Catalogue: rt-con-algebra-ind-object-k. -/
def kostantIndAlgebra (𝔫' : LieSubalgebra R L) (ψ : LieAlgebra.LieCharacter R 𝔫') :
    Submodule R (Dh.D ⧸ Dh.whittakerRelations 𝔫' ψ) :=
  ⨅ y : 𝔫', LinearMap.ker (Dh.adCoinvariants 𝔫' ψ y)

variable {Dh} {𝔫' : LieSubalgebra R L} {ψ : LieAlgebra.LieCharacter R 𝔫'}

/-- Membership in `K`: `[d] ∈ K` iff `dρ(y) d` is a relation for every `y ∈ ň⁻`.
See more: Bezrukavnikov–Finkelberg, Equivariant Satake category and Kostant–Whittaker reduction,
p. 25, prose.
Catalogue: rt-con-algebra-ind-object-k. -/
theorem mk_mem_kostantIndAlgebra_iff {d : Dh.D} :
    Submodule.Quotient.mk d ∈ Dh.kostantIndAlgebra 𝔫' ψ ↔
      ∀ y : 𝔫', Dh.ad (y : L) d ∈ Dh.whittakerRelations 𝔫' ψ := by
  simp only [kostantIndAlgebra, Submodule.mem_iInf, LinearMap.mem_ker]
  exact forall_congr' fun y => Submodule.Quotient.mk_eq_zero _

variable (Dh 𝔫' ψ)

/-- The multiplication `[a] [a'] = [a a']` of `K` (well defined: the relations form a left
ideal, and `(ỹ - ψ(y)) a' = a' (ỹ - ψ(y)) + ℏ dρ(y) a'` with `dρ(y) a'` a relation on `K`).
See more: Bezrukavnikov–Finkelberg, Equivariant Satake category and Kostant–Whittaker reduction,
p. 25, prose.
Catalogue: rt-con-algebra-ind-object-k. -/
def kostantMul :
    Dh.kostantIndAlgebra 𝔫' ψ →ₗ[R] Dh.kostantIndAlgebra 𝔫' ψ →ₗ[R] Dh.kostantIndAlgebra 𝔫' ψ :=
  have hl : ∀ (a b : Dh.D), b ∈ Dh.whittakerRelations 𝔫' ψ →
      a * b ∈ Dh.whittakerRelations 𝔫' ψ := fun a b hb => by
    induction hb using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨y, c, rfl⟩ := hx
      exact Submodule.subset_span ⟨y, a * c, by rw [mul_sub, mul_assoc, mul_smul_comm]⟩
    | zero => rw [mul_zero]; exact zero_mem _
    | add x y _ _ hx hy => rw [mul_add]; exact add_mem hx hy
    | smul r x _ hx => rw [mul_smul_comm]; exact Submodule.smul_mem _ r hx
  have hr : ∀ (b a : Dh.D), b ∈ Dh.whittakerRelations 𝔫' ψ →
      Submodule.Quotient.mk a ∈ Dh.kostantIndAlgebra 𝔫' ψ →
      b * a ∈ Dh.whittakerRelations 𝔫' ψ := fun b a hb ha => by
    induction hb using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨y, c, rfl⟩ := hx
      have e : (c * Dh.reduced (gen R (y : L)) - ψ y • c) * a =
          (c * a * Dh.reduced (gen R (y : L)) - ψ y • (c * a)) +
            c * (Dh.reduced (hbar R L) * Dh.ad (y : L) a) := by
        rw [Dh.hbar_ad]
        simp only [sub_mul, mul_sub, smul_mul_assoc, mul_assoc]
        abel
      rw [e]
      exact add_mem (Submodule.subset_span ⟨y, c * a, rfl⟩)
        (hl _ _ (hl _ _ (mk_mem_kostantIndAlgebra_iff.1 ha y)))
    | zero => rw [zero_mul]; exact zero_mem _
    | add x y _ _ hx hy => rw [add_mul]; exact add_mem hx hy
    | smul r x _ hx => rw [smul_mul_assoc]; exact Submodule.smul_mem _ r hx
  let W := Dh.whittakerRelations 𝔫' ψ
  let μ : Dh.D ⧸ W →ₗ[R] Dh.D →ₗ[R] Dh.D ⧸ W :=
    W.liftQ ((LinearMap.mul R Dh.D).flip.compr₂ W.mkQ) fun a' ha' => LinearMap.mem_ker.2 <|
      LinearMap.ext fun a => (Submodule.Quotient.mk_eq_zero _).2 (hl a a' ha')
  have hμ : ∀ k : Dh.kostantIndAlgebra 𝔫' ψ, W ≤ LinearMap.ker (μ k) := fun ⟨x, hx⟩ b hb => by
    obtain ⟨a', rfl⟩ := Submodule.Quotient.mk_surjective _ x
    exact (Submodule.Quotient.mk_eq_zero _).2 (hr b a' hb hx)
  have hK : ∀ k k' : Dh.kostantIndAlgebra 𝔫' ψ,
      W.liftQ (μ k') (hμ k') k ∈ Dh.kostantIndAlgebra 𝔫' ψ := fun ⟨x, hx⟩ ⟨x', hx'⟩ => by
    obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    obtain ⟨a', rfl⟩ := Submodule.Quotient.mk_surjective _ x'
    refine mk_mem_kostantIndAlgebra_iff.2 fun y => ?_
    show Dh.ad (y : L) (a * a') ∈ Dh.whittakerRelations 𝔫' ψ
    rw [Dh.ad_mul]
    exact add_mem (hr _ _ (mk_mem_kostantIndAlgebra_iff.1 hx y) hx')
      (hl _ _ (mk_mem_kostantIndAlgebra_iff.1 hx' y))
  LinearMap.mk₂ R (fun k k' => ⟨W.liftQ (μ k') (hμ k') k, hK k k'⟩)
    (fun k₁ k₂ k' => Subtype.ext (map_add _ _ _)) (fun c k k' => Subtype.ext (map_smul _ _ _))
    (fun ⟨x, _⟩ k₁ k₂ => by
      obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ x
      exact Subtype.ext (show μ (k₁ + k₂ : Dh.kostantIndAlgebra 𝔫' ψ) a = μ k₁ a + μ k₂ a by
        rw [Submodule.coe_add, map_add, LinearMap.add_apply]))
    (fun c ⟨x, _⟩ k' => by
      obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ x
      exact Subtype.ext (show μ (c • k' : Dh.kostantIndAlgebra 𝔫' ψ) a = c • μ k' a by
        rw [Submodule.coe_smul, map_smul, LinearMap.smul_apply]))

/-- The unit `Uℏ → K`, `b ↦ [residual b]` (`Ň⁻`-invariant: `dρ` kills the residual copy).
See more: Bezrukavnikov–Finkelberg, Equivariant Satake category and Kostant–Whittaker reduction,
p. 25, prose.
Catalogue: rt-con-algebra-ind-object-k. -/
def kostantUnit : Uℏ →ₗ[R] Dh.kostantIndAlgebra 𝔫' ψ :=
  LinearMap.codRestrict _ ((Dh.whittakerRelations 𝔫' ψ).mkQ ∘ₗ Dh.residual.toLinearMap) fun b =>
    mk_mem_kostantIndAlgebra_iff.2 fun y => by
      rw [AlgHom.toLinearMap_apply, Dh.ad_residual]
      exact zero_mem _

/-- The residual HC bimodule structure of `K`: `a ⊗ b` acts by `k ↦ a k b`.
See more: Bezrukavnikov–Finkelberg, Equivariant Satake category and Kostant–Whittaker reduction,
p. 25, prose.
Catalogue: rt-con-algebra-ind-object-k. -/
def residualAction (a b : Uℏ) : Dh.kostantIndAlgebra 𝔫' ψ →ₗ[R] Dh.kostantIndAlgebra 𝔫' ψ :=
  let f : Dh.D →ₗ[R] Dh.D :=
    LinearMap.mulLeft R (Dh.residual a) ∘ₗ LinearMap.mulRight R (Dh.residual b)
  have hf : ∀ (y : L) d, Dh.ad y (f d) = f (Dh.ad y d) := fun y d => by
    simp only [f, LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply,
      Dh.ad_mul, Dh.ad_residual, zero_mul, add_zero, mul_zero, zero_add]
  let g := Submodule.mapQ (Dh.whittakerRelations 𝔫' ψ) (Dh.whittakerRelations 𝔫' ψ) f <| by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨y, c, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_comap]
    refine Submodule.subset_span ⟨y, f c, ?_⟩
    simp only [f, LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply,
      sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, mul_assoc, (Dh.commute _ b).eq]
  g.restrict fun x hx => by
    obtain ⟨d, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    simp only [kostantIndAlgebra, Submodule.mem_iInf, LinearMap.mem_ker] at hx ⊢
    intro y
    have h0 := congrArg g (hx y)
    rw [map_zero] at h0
    refine Eq.trans ?_ h0
    show Submodule.Quotient.mk (Dh.ad (y : L) (f d)) = Submodule.Quotient.mk (f (Dh.ad (y : L) d))
    rw [hf]

variable {Dh 𝔫' ψ}

/-- Extensionality for `R`-linear endomorphisms of `K`, on representatives.
See more: Bezrukavnikov–Finkelberg, Equivariant Satake category and Kostant–Whittaker reduction,
p. 25, prose.
Catalogue: rt-con-algebra-ind-object-k. -/
theorem kostantIndAlgebra_hom_ext {f g : Dh.kostantIndAlgebra 𝔫' ψ →ₗ[R] Dh.kostantIndAlgebra 𝔫' ψ}
    (h : ∀ d (hd : Submodule.Quotient.mk d ∈ Dh.kostantIndAlgebra 𝔫' ψ),
      (f ⟨_, hd⟩ : Dh.D ⧸ Dh.whittakerRelations 𝔫' ψ) = g ⟨_, hd⟩) : f = g :=
  LinearMap.ext fun ⟨x, hx⟩ => by
    obtain ⟨d, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    exact Subtype.ext (h d hx)

/-- `residualAction a b [d] = [residual a · d · residual b]`.
See more: Bezrukavnikov–Finkelberg, Equivariant Satake category and Kostant–Whittaker reduction,
p. 25, prose.
Catalogue: rt-con-algebra-ind-object-k. -/
theorem residualAction_mk (a b : Uℏ) {d : Dh.D}
    (hd : Submodule.Quotient.mk d ∈ Dh.kostantIndAlgebra 𝔫' ψ) :
    (Dh.residualAction 𝔫' ψ a b ⟨_, hd⟩ : Dh.D ⧸ Dh.whittakerRelations 𝔫' ψ) =
      Submodule.Quotient.mk (Dh.residual a * (d * Dh.residual b)) :=
  rfl

variable (Dh 𝔫' ψ)

/-- The left residual action `a ↦ (k ↦ a k)` of `Uℏ` on `K`, as a ring map.
See more: Bezrukavnikov–Finkelberg, Equivariant Satake category and Kostant–Whittaker reduction,
p. 25, prose.
Catalogue: rt-con-algebra-ind-object-k. -/
def residualLeft : Uℏ →+* Module.End R (Dh.kostantIndAlgebra 𝔫' ψ) where
  toFun a := Dh.residualAction 𝔫' ψ a 1
  map_one' := kostantIndAlgebra_hom_ext fun d hd => by
    rw [residualAction_mk]; simp only [map_one, mul_one, one_mul, Module.End.one_apply]
  map_mul' a a' := kostantIndAlgebra_hom_ext fun d hd => by
    show Submodule.Quotient.mk (Dh.residual (a * a') * (d * Dh.residual 1)) =
      Submodule.Quotient.mk (Dh.residual a * (Dh.residual a' * (d * Dh.residual 1) * Dh.residual 1))
    simp only [map_mul, map_one, mul_one, mul_assoc]
  map_zero' := kostantIndAlgebra_hom_ext fun d hd => by
    rw [residualAction_mk]
    simp only [map_zero, map_one, mul_one, zero_mul, Submodule.Quotient.mk_zero,
      LinearMap.zero_apply, ZeroMemClass.coe_zero]
  map_add' a a' := kostantIndAlgebra_hom_ext fun d hd => by
    rw [residualAction_mk, LinearMap.add_apply, Submodule.coe_add, residualAction_mk,
      residualAction_mk, map_add, add_mul, Submodule.Quotient.mk_add]

/-- The right residual action `b ↦ (k ↦ k b)` of `Uℏ` on `K`, as a ring map from `Uℏᵐᵒᵖ`.
See more: Bezrukavnikov–Finkelberg, Equivariant Satake category and Kostant–Whittaker reduction,
p. 25, prose.
Catalogue: rt-con-algebra-ind-object-k. -/
def residualRight : Uℏᵐᵒᵖ →+* Module.End R (Dh.kostantIndAlgebra 𝔫' ψ) where
  toFun b := Dh.residualAction 𝔫' ψ 1 b.unop
  map_one' := kostantIndAlgebra_hom_ext fun d hd => by
    rw [residualAction_mk]
    simp only [map_one, MulOpposite.unop_one, mul_one, one_mul, Module.End.one_apply]
  map_mul' b b' := kostantIndAlgebra_hom_ext fun d hd => by
    show Submodule.Quotient.mk (Dh.residual 1 * (d * Dh.residual (b * b').unop)) =
      Submodule.Quotient.mk (Dh.residual 1 *
        (Dh.residual 1 * (d * Dh.residual b'.unop) * Dh.residual b.unop))
    simp only [map_one, MulOpposite.unop_mul, map_mul, one_mul, mul_assoc]
  map_zero' := kostantIndAlgebra_hom_ext fun d hd => by
    rw [residualAction_mk]
    simp only [map_one, MulOpposite.unop_zero, map_zero, mul_zero, Submodule.Quotient.mk_zero,
      LinearMap.zero_apply, ZeroMemClass.coe_zero]
  map_add' b b' := kostantIndAlgebra_hom_ext fun d hd => by
    rw [residualAction_mk, LinearMap.add_apply, Submodule.coe_add, residualAction_mk,
      residualAction_mk, MulOpposite.unop_add, map_add, mul_add, mul_add,
      Submodule.Quotient.mk_add]

/-- The residual left `Uℏ`-module structure of `K` (the HC bimodule convention of this module).
See more: Bezrukavnikov–Finkelberg, Equivariant Satake category and Kostant–Whittaker reduction,
p. 25, prose.
Catalogue: rt-con-algebra-ind-object-k. -/
instance residualModule : Module Uℏ (Dh.kostantIndAlgebra 𝔫' ψ) :=
  Module.compHom _ (Dh.residualLeft 𝔫' ψ)

/-- The residual right `Uℏ`-module structure of `K`.
See more: Bezrukavnikov–Finkelberg, Equivariant Satake category and Kostant–Whittaker reduction,
p. 25, prose.
Catalogue: rt-con-algebra-ind-object-k. -/
instance residualModuleOp : Module Uℏᵐᵒᵖ (Dh.kostantIndAlgebra 𝔫' ψ) :=
  Module.compHom _ (Dh.residualRight 𝔫' ψ)

/-- The residual left action of `Uℏ` on `K` is `R`-compatible.
See more: Bezrukavnikov–Finkelberg, Equivariant Satake category and Kostant–Whittaker reduction,
p. 25, prose.
Catalogue: rt-con-algebra-ind-object-k. -/
instance residualIsScalarTower : IsScalarTower R Uℏ (Dh.kostantIndAlgebra 𝔫' ψ) :=
  ⟨fun c a k => by
    refine congrArg (fun f => f k) (kostantIndAlgebra_hom_ext (f := Dh.residualLeft 𝔫' ψ (c • a))
      (g := c • Dh.residualLeft 𝔫' ψ a) fun d hd => ?_)
    show _ = c • (Dh.residualAction 𝔫' ψ a 1 ⟨_, hd⟩ : Dh.D ⧸ Dh.whittakerRelations 𝔫' ψ)
    rw [show Dh.residualLeft 𝔫' ψ (c • a) = Dh.residualAction 𝔫' ψ (c • a) 1 from rfl,
      residualAction_mk, residualAction_mk, map_smul, smul_mul_assoc, Submodule.Quotient.mk_smul]⟩

/-- The residual right action of `Uℏ` on `K` is `R`-compatible.
See more: Bezrukavnikov–Finkelberg, Equivariant Satake category and Kostant–Whittaker reduction,
p. 25, prose.
Catalogue: rt-con-algebra-ind-object-k. -/
instance residualIsScalarTowerOp : IsScalarTower R Uℏᵐᵒᵖ (Dh.kostantIndAlgebra 𝔫' ψ) :=
  ⟨fun c b k => by
    refine congrArg (fun f => f k) (kostantIndAlgebra_hom_ext (f := Dh.residualRight 𝔫' ψ (c • b))
      (g := c • Dh.residualRight 𝔫' ψ b) fun d hd => ?_)
    show _ = c • (Dh.residualAction 𝔫' ψ 1 b.unop ⟨_, hd⟩ : Dh.D ⧸ Dh.whittakerRelations 𝔫' ψ)
    rw [show Dh.residualRight 𝔫' ψ (c • b) = Dh.residualAction 𝔫' ψ 1 (c • b).unop from rfl,
      residualAction_mk, residualAction_mk, MulOpposite.unop_smul, map_smul, mul_smul_comm,
      mul_smul_comm, Submodule.Quotient.mk_smul]⟩

/-- The residual left and right actions of `Uℏ` on `K` commute.
See more: Bezrukavnikov–Finkelberg, Equivariant Satake category and Kostant–Whittaker reduction,
p. 25, prose.
Catalogue: rt-con-algebra-ind-object-k. -/
instance residualSMulCommClass : SMulCommClass Uℏ Uℏᵐᵒᵖ (Dh.kostantIndAlgebra 𝔫' ψ) :=
  ⟨fun a b k => by
    refine congrArg (fun f => f k) (kostantIndAlgebra_hom_ext
      (f := Dh.residualLeft 𝔫' ψ a * Dh.residualRight 𝔫' ψ b)
      (g := Dh.residualRight 𝔫' ψ b * Dh.residualLeft 𝔫' ψ a) fun d hd => ?_)
    show Submodule.Quotient.mk (Dh.residual a * (Dh.residual 1 * (d * Dh.residual b.unop) *
        Dh.residual 1)) = Submodule.Quotient.mk (Dh.residual 1 *
          (Dh.residual a * (d * Dh.residual 1) * Dh.residual b.unop))
    simp only [map_one, one_mul, mul_one, mul_assoc]⟩

/-- The residual infinitesimal `Ǧ`-action `dρ'(x)` on `K` (it preserves the relations, fixing the
reduced copy, and the invariants, commuting with `dρ`).
See more: Bezrukavnikov–Finkelberg, Equivariant Satake category and Kostant–Whittaker reduction,
p. 25, prose.
Catalogue: rt-con-algebra-ind-object-k. -/
def kostantResidualAd (ρ' : Dh.ResidualAd) (x : L) :
    Dh.kostantIndAlgebra 𝔫' ψ →ₗ[R] Dh.kostantIndAlgebra 𝔫' ψ :=
  let W := Dh.whittakerRelations 𝔫' ψ
  have hW : W ≤ W.comap (ρ'.toLieHom x) := Submodule.span_le.2 <| by
    rintro _ ⟨y, b, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_comap, map_sub, map_smul, ρ'.map_mul, ρ'.map_reduced,
      mul_zero, add_zero]
    exact Submodule.subset_span ⟨y, _, rfl⟩
  (W.mapQ W (ρ'.toLieHom x) hW).restrict fun k hk => by
    obtain ⟨d, rfl⟩ := Submodule.Quotient.mk_surjective _ k
    refine mk_mem_kostantIndAlgebra_iff.2 fun y => ?_
    have h := hW (mk_mem_kostantIndAlgebra_iff.1 hk y)
    rwa [Submodule.mem_comap, ρ'.commute_ad] at h

end HbarDiffOperators

end UniversalEnvelopingAlgebra

end
