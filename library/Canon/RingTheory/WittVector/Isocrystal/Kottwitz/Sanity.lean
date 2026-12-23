import Canon.RingTheory.WittVector.Isocrystal.Kottwitz
import Canon.Lemmas.FoundationalLemmas.Isocrystal.CocharacterImage
import Canon.Lemmas.FoundationalLemmas.Isocrystal.CocharacterTorsion
import Canon.Lemmas.FoundationalLemmas.Isocrystal.Conjugacy
import Canon.Lemmas.FoundationalLemmas.Isocrystal.FixedFieldPadic
import Canon.Lemmas.FoundationalLemmas.Isocrystal.GeneralLinear
import Canon.Lemmas.FoundationalLemmas.Isocrystal.GIsocrystalLaws
import Canon.Lemmas.FoundationalLemmas.Isocrystal.MixedSlope
import Canon.Lemmas.FoundationalLemmas.Isocrystal.Multiplicative
import Canon.Lemmas.FoundationalLemmas.Isocrystal.MultiplicativeGroup
import Canon.Lemmas.FoundationalLemmas.Isocrystal.Slope
import Canon.Lemmas.FoundationalLemmas.Isocrystal.SlopeMorphism
import Canon.Lemmas.FoundationalLemmas.Isocrystal.TensorFunctor
import Canon.Lemmas.FoundationalLemmas.Isocrystal.TorusKottwitzSet

/-!
# Tests for representations of group functors and isocrystals with `G`-structure

A representation of `G` on `V` is a morphism `G ⟶ GL_V`; the representations of `𝔾ₘ` decompose by
weights.  An isocrystal with `G`-structure respects tensor products, their symmetry, kernels,
sums and maps of groups, and is `σ ⊗ 1` on trivial representations; for the group of
order two it is a sign, for `G = GL_V` every Frobenius on `L ⊗ V` occurs once, and for `G = 𝔾ₘ`
it is `b σ` for exactly one `b`, isomorphism being `σ`-conjugacy, so that over an algebraically
closed field the isomorphism classes are indexed by the integers.  The last tests fix the values of
the slope subspaces, the fixed field `ℚ_p` of `σ`, the twist, the height, the slope morphism and
the image of a cocharacter.
-/

noncomputable section

open CategoryTheory TensorProduct WittVector FoundationalLemmas.Isocrystal
open scoped Isocrystal

namespace KottwitzSanity

set_option backward.isDefEq.respectTransparency.types false

section Representation

variable {F : Type} [Field F]

/-- A representation of `G` on `V` is the same as a morphism of group functors `G ⟶ GL_V`, with
the same action on every algebra. -/
theorem representation_equiv_generalLinear (G : CommAlgCat.{0} F ⥤ GrpCat.{0}) (V : Type)
    [AddCommGroup V] [Module F V] :
    ∃ e : AlgebraicGroup.Representation G V ≃ (G ⟶ Module.generalLinearGroupFunctor F V),
      ∀ (ρ : AlgebraicGroup.Representation G V) (R : CommAlgCat.{0} F) (g : G.obj R),
        ((e ρ).app R).hom g = ρ.act R g :=
  ⟨representationEquiv, fun _ _ _ => rfl⟩

/-- The character of weight two takes `3` to multiplication by `9`. -/
theorem character_two_at_three :
    ((character ℚ 2).act (CommAlgCat.of ℚ ℚ) (Units.mk0 (3 : ℚ) three_ne_zero)).1
      (1 ⊗ₜ (1 : ℚ)) = (9 : ℚ) ⊗ₜ (1 : ℚ) := by
  refine (character_act_one ℚ 2 (CommAlgCat.of ℚ ℚ) (Units.mk0 (3 : ℚ) three_ne_zero)).trans ?_
  norm_num [zpow_ofNat]

/-- No representation of `𝔾ₘ` on a line is trivial at `ℚ` and of weight one at `ℚ × ℚ`: the
actions at different algebras are tied by the diagonal `ℚ → ℚ × ℚ`. -/
theorem not_exists_mixed_weights :
    ¬ ∃ ρ : AlgebraicGroup.Representation (multiplicative ℚ) ℚ,
      (∀ g : ℚˣ, (ρ.act (CommAlgCat.of ℚ ℚ) g).1 (1 ⊗ₜ (1 : ℚ)) = 1 ⊗ₜ (1 : ℚ)) ∧
        ∀ g : (ℚ × ℚ)ˣ, (ρ.act (CommAlgCat.of ℚ (ℚ × ℚ)) g).1 (1 ⊗ₜ (1 : ℚ)) =
          (g : ℚ × ℚ) ⊗ₜ (1 : ℚ) := by
  rintro ⟨ρ, h₁, h₂⟩
  let d : CommAlgCat.of ℚ ℚ ⟶ CommAlgCat.of ℚ (ℚ × ℚ) :=
    CommAlgCat.ofHom (Algebra.ofId ℚ (ℚ × ℚ))
  let u : ℚˣ := Units.mk0 2 two_ne_zero
  have h := ρ.natural d u (1 ⊗ₜ (1 : ℚ))
  rw [LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply, map_one] at h
  have h' := (h₂ (Units.map (d.hom : ℚ →* ℚ × ℚ) u)).symm.trans
    (h.trans ((congrArg _ (h₁ u)).trans (LinearMap.rTensor_tmul _ _ _ _)))
  have h'' := congrArg (fun z => (AlgebraTensorModule.rid ℚ (ℚ × ℚ) (ℚ × ℚ) z).1) h'
  simp [d, u] at h''

/-- In a representation of the group of order two the generator acts as an involution. -/
theorem order_two_act_involutive {V : Type} [AddCommGroup V] [Module F V]
    (ρ : AlgebraicGroup.Representation ((Functor.const _).obj (GrpCat.of ℤˣ)) V)
    (R : CommAlgCat.{0} F) (x : R ⊗[F] V) :
    (ρ.act R (-1 : ℤˣ)).1 ((ρ.act R (-1 : ℤˣ)).1 x) = x := by
  rw [← Module.End.mul_apply, ← Units.val_mul, ← map_mul]
  exact congrArg (fun u : LinearMap.GeneralLinearGroup R (R ⊗[F] V) => u.1 x)
    ((congrArg _ (show (-1 : ℤˣ) * -1 = 1 by simp)).trans (map_one _))

/-- The trivial group has only the trivial representation on a space. -/
theorem trivial_group_subsingleton (V : Type) [AddCommGroup V] [Module F V] :
    Subsingleton (AlgebraicGroup.Representation
      ((Functor.const (CommAlgCat.{0} F)).obj (GrpCat.of PUnit)) V) := by
  refine ⟨fun ρ ρ' => ?_⟩
  obtain ⟨a, _⟩ := ρ
  obtain ⟨a', _⟩ := ρ'
  congr
  funext R
  refine MonoidHom.ext fun g => ?_
  have hg : g = 1 := @Subsingleton.elim PUnit inferInstance g 1
  rw [hg, map_one, map_one]

/-- Every vector of a representation of `𝔾ₘ` is a finite sum of vectors on each of which `g` acts
by multiplication by a power of `g`. -/
theorem multiplicative_weight_decomposition {V : Type} [AddCommGroup V] [Module F V]
    (ρ : AlgebraicGroup.Representation (multiplicative F) V) (v : V) :
    ∃ (s : Finset ℤ) (w : ℤ → V), v = ∑ n ∈ s, w n ∧
      ∀ (n : ℤ) (R : CommAlgCat.{0} F) (g : Rˣ),
        (ρ.act R g).1 (1 ⊗ₜ w n) = ((g ^ n : Rˣ) : R) ⊗ₜ w n :=
  let ⟨s, _, hs⟩ := exists_sum_weightComponent ρ v
  ⟨s, fun n => weightComponent ρ n v, hs, fun n R g => act_weightComponent ρ n v R g⟩

end Representation

section Isocrystal

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [CharP k p] [PerfectRing k p]

/-- `f` commutes with the actions of `G` on its source and target. -/
def IsEquivariant {G : CommAlgCat.{0} (FixedField p k) ⥤ GrpCat.{0}} {V W : Type} [AddCommGroup V]
    [Module (FixedField p k) V] [AddCommGroup W] [Module (FixedField p k) W]
    (ρ : AlgebraicGroup.Representation G V) (ρ' : AlgebraicGroup.Representation G W)
    (f : V →ₗ[FixedField p k] W) : Prop :=
  ∀ R g x, (ρ'.act R g).1 (f.lTensor R x) = f.lTensor R ((ρ.act R g).1 x)

/-- `τ` is the tensor product of `ρ` and `ρ'`: it acts on each factor of `v ⊗ w`. -/
def IsTensorOf {G : CommAlgCat.{0} (FixedField p k) ⥤ GrpCat.{0}} {V W : Type} [AddCommGroup V]
    [Module (FixedField p k) V] [AddCommGroup W] [Module (FixedField p k) W]
    (ρ : AlgebraicGroup.Representation G V) (ρ' : AlgebraicGroup.Representation G W)
    (τ : AlgebraicGroup.Representation G (V ⊗[FixedField p k] W)) : Prop :=
  ∀ (R : CommAlgCat.{0} (FixedField p k)) g v w,
    AlgebraTensorModule.distribBaseChange (FixedField p k) R V W
        ((τ.act R g).1 (1 ⊗ₜ (v ⊗ₜ w))) =
      (ρ.act R g).1 (1 ⊗ₜ v) ⊗ₜ (ρ'.act R g).1 (1 ⊗ₜ w)

/-- The vector of `L ⊗ (V ⊗ W)` of a vector of `L ⊗ V` and one of `L ⊗ W`. -/
def joined {V W : Type} [AddCommGroup V] [Module (FixedField p k) V] [AddCommGroup W]
    [Module (FixedField p k) W] (x : K(p, k) ⊗[FixedField p k] V)
    (y : K(p, k) ⊗[FixedField p k] W) : K(p, k) ⊗[FixedField p k] (V ⊗[FixedField p k] W) :=
  (AlgebraTensorModule.distribBaseChange (FixedField p k) K(p, k) V W).symm (x ⊗ₜ y)

/-- A family of Frobenius maps, one for each finite-dimensional representation. -/
abbrev FrobFamily (G : CommAlgCat.{0} (FixedField p k) ⥤ GrpCat.{0}) : Type 1 :=
  ∀ {V : Type} [AddCommGroup V] [Module (FixedField p k) V] [FiniteDimensional (FixedField p k) V],
    AlgebraicGroup.Representation G V →
      (K(p, k) ⊗[FixedField p k] V) ≃ᶠˡ[p, k] (K(p, k) ⊗[FixedField p k] V)

/-- A family of Frobenius maps is natural in equivariant maps. -/
def IsNatural {G : CommAlgCat.{0} (FixedField p k) ⥤ GrpCat.{0}} (frob : FrobFamily G) : Prop :=
  ∀ {V W : Type} [AddCommGroup V] [Module (FixedField p k) V]
    [FiniteDimensional (FixedField p k) V] [AddCommGroup W] [Module (FixedField p k) W]
    [FiniteDimensional (FixedField p k) W] (ρ : AlgebraicGroup.Representation G V)
    (ρ' : AlgebraicGroup.Representation G W) (f : V →ₗ[FixedField p k] W),
    IsEquivariant ρ ρ' f → ∀ x, frob ρ' (f.lTensor _ x) = f.lTensor _ (frob ρ x)

/-- A family of Frobenius maps respects tensor products. -/
def IsMultiplicative {G : CommAlgCat.{0} (FixedField p k) ⥤ GrpCat.{0}}
    (frob : FrobFamily G) : Prop :=
  ∀ {V W : Type} [AddCommGroup V] [Module (FixedField p k) V]
    [FiniteDimensional (FixedField p k) V] [AddCommGroup W] [Module (FixedField p k) W]
    [FiniteDimensional (FixedField p k) W] (ρ : AlgebraicGroup.Representation G V)
    (ρ' : AlgebraicGroup.Representation G W)
    (τ : AlgebraicGroup.Representation G (V ⊗[FixedField p k] W)),
    IsTensorOf ρ ρ' τ → ∀ v w,
      AlgebraTensorModule.distribBaseChange (FixedField p k) _ V W (frob τ (1 ⊗ₜ (v ⊗ₜ w))) =
        frob ρ (1 ⊗ₜ v) ⊗ₜ frob ρ' (1 ⊗ₜ w)

/-- The group functor `GL_V`. -/
abbrev linearGroup (V : Type) [AddCommGroup V] [Module (FixedField p k) V] :
    CommAlgCat.{0} (FixedField p k) ⥤ GrpCat.{0} :=
  Module.generalLinearGroupFunctor (FixedField p k) V

/-- The isocrystals of `b` and `d` on the standard representation of `GL_V` are isomorphic. -/
def IsStandardIso {V : Type} [AddCommGroup V] [Module (FixedField p k) V]
    [FiniteDimensional (FixedField p k) V]
    (b d : (linearGroup V).obj (fieldL p k)) : Prop :=
  ∃ θ : (K(p, k) ⊗[FixedField p k] V) ≃ₗ[K(p, k)] (K(p, k) ⊗[FixedField p k] V), ∀ x,
    (GIsocrystal.ofElement d).frob (standard (FixedField p k) V) (θ x) =
      θ ((GIsocrystal.ofElement b).frob (standard (FixedField p k) V) x)

/-- Two isocrystals with `G`-structure are isomorphic: linear bijections, natural in the
representation and compatible with tensor products, carry one Frobenius to the other. -/
def IsIsomorphic {G : CommAlgCat.{0} (FixedField p k) ⥤ GrpCat.{0}}
    (N N' : GIsocrystal p k G) : Prop :=
  ∃ θ : ∀ {V : Type} [AddCommGroup V] [Module (FixedField p k) V]
      [FiniteDimensional (FixedField p k) V], AlgebraicGroup.Representation G V →
        (K(p, k) ⊗[FixedField p k] V) ≃ₗ[K(p, k)] (K(p, k) ⊗[FixedField p k] V),
    (∀ {V : Type} [AddCommGroup V] [Module (FixedField p k) V]
        [FiniteDimensional (FixedField p k) V] (ρ : AlgebraicGroup.Representation G V)
        (x : K(p, k) ⊗[FixedField p k] V), N'.frob ρ (θ ρ x) = θ ρ (N.frob ρ x)) ∧
    (∀ {V W : Type} [AddCommGroup V] [Module (FixedField p k) V]
        [FiniteDimensional (FixedField p k) V] [AddCommGroup W] [Module (FixedField p k) W]
        [FiniteDimensional (FixedField p k) W] (ρ : AlgebraicGroup.Representation G V)
        (ρ' : AlgebraicGroup.Representation G W) (f : V →ₗ[FixedField p k] W),
      IsEquivariant ρ ρ' f → ∀ x, θ ρ' (f.lTensor _ x) = f.lTensor _ (θ ρ x)) ∧
    ∀ {V W : Type} [AddCommGroup V] [Module (FixedField p k) V]
      [FiniteDimensional (FixedField p k) V] [AddCommGroup W] [Module (FixedField p k) W]
      [FiniteDimensional (FixedField p k) W] (ρ : AlgebraicGroup.Representation G V)
      (ρ' : AlgebraicGroup.Representation G W)
      (τ : AlgebraicGroup.Representation G (V ⊗[FixedField p k] W)),
      IsTensorOf ρ ρ' τ → ∀ v w,
      AlgebraTensorModule.distribBaseChange (FixedField p k) _ V W (θ τ (1 ⊗ₜ (v ⊗ₜ w))) =
        θ ρ (1 ⊗ₜ v) ⊗ₜ θ ρ' (1 ⊗ₜ w)

/-- On a trivial representation every isocrystal with `G`-structure fixes each `1 ⊗ v`: it is
`σ ⊗ 1`. -/
theorem frob_trivial_fixes {G : CommAlgCat.{0} (FixedField p k) ⥤ GrpCat.{0}}
    (N : GIsocrystal p k G) {V : Type} [AddCommGroup V] [Module (FixedField p k) V]
    [FiniteDimensional (FixedField p k) V] (v : V) :
    N.frob (trivialRepresentation (FixedField p k) G V) (1 ⊗ₜ v) = 1 ⊗ₜ v :=
  (frob_eq_baseChange_of_trivial N _ (fun _ => rfl) _).trans (frobeniusBaseChange_one_tmul v)

/-- The trivial group has only one isocrystal structure. -/
theorem frob_unique_of_trivial_group {G : CommAlgCat.{0} (FixedField p k) ⥤ GrpCat.{0}}
    (hG : ∀ R, Subsingleton (G.obj R)) (N N' : GIsocrystal p k G) {V : Type} [AddCommGroup V]
    [Module (FixedField p k) V] [FiniteDimensional (FixedField p k) V]
    (ρ : AlgebraicGroup.Representation G V) (x : K(p, k) ⊗[FixedField p k] V) :
    N.frob ρ x = N'.frob ρ x :=
  (frob_eq_baseChange_of_subsingleton N hG ρ x).trans
    (frob_eq_baseChange_of_subsingleton N' hG ρ x).symm

/-- Every two representations have a tensor product, on which the Frobenius is the tensor product
of the two Frobenius maps. -/
theorem tensor_law {G : CommAlgCat.{0} (FixedField p k) ⥤ GrpCat.{0}} (N : GIsocrystal p k G)
    {V W : Type} [AddCommGroup V] [Module (FixedField p k) V] [FiniteDimensional (FixedField p k) V]
    [AddCommGroup W] [Module (FixedField p k) W] [FiniteDimensional (FixedField p k) W]
    (ρ : AlgebraicGroup.Representation G V) (ρ' : AlgebraicGroup.Representation G W) :
    ∃ τ : AlgebraicGroup.Representation G (V ⊗[FixedField p k] W), IsTensorOf ρ ρ' τ ∧
      ∀ (x : K(p, k) ⊗[FixedField p k] V) (y : K(p, k) ⊗[FixedField p k] W),
        AlgebraTensorModule.distribBaseChange (FixedField p k) K(p, k) V W
            (N.frob τ (joined x y)) =
          N.frob ρ x ⊗ₜ N.frob ρ' y :=
  ⟨tensorRepresentation ρ ρ', tensorRepresentation_act ρ ρ', frob_tensorRepresentation N ρ ρ'⟩

/-- The Frobenius commutes with the symmetry of the tensor product. -/
theorem tensor_symmetry {G : CommAlgCat.{0} (FixedField p k) ⥤ GrpCat.{0}}
    (N : GIsocrystal p k G) {V W : Type} [AddCommGroup V] [Module (FixedField p k) V]
    [FiniteDimensional (FixedField p k) V] [AddCommGroup W] [Module (FixedField p k) W]
    [FiniteDimensional (FixedField p k) W] (ρ : AlgebraicGroup.Representation G V)
    (ρ' : AlgebraicGroup.Representation G W) (x) :
    N.frob (tensorRepresentation ρ' ρ)
        ((TensorProduct.comm (FixedField p k) V W).toLinearMap.lTensor _ x) =
      (TensorProduct.comm (FixedField p k) V W).toLinearMap.lTensor _
        (N.frob (tensorRepresentation ρ ρ') x) :=
  frob_tensor_comm N ρ ρ' x

/-- The Frobenius carries an invariant pairing to its `σ`-twist. -/
theorem tensor_pairing {G : CommAlgCat.{0} (FixedField p k) ⥤ GrpCat.{0}}
    (N : GIsocrystal p k G) {V W : Type} [AddCommGroup V] [Module (FixedField p k) V]
    [FiniteDimensional (FixedField p k) V] [AddCommGroup W] [Module (FixedField p k) W]
    [FiniteDimensional (FixedField p k) W] (ρ : AlgebraicGroup.Representation G V)
    (ρ' : AlgebraicGroup.Representation G W)
    (e : V ⊗[FixedField p k] W →ₗ[FixedField p k] FixedField p k)
    (he : IsEquivariant (tensorRepresentation ρ ρ') (trivialRepresentation (FixedField p k) G _) e)
    (x : K(p, k) ⊗[FixedField p k] V) (y : K(p, k) ⊗[FixedField p k] W) :
    e.lTensor K(p, k) (joined (N.frob ρ x) (N.frob ρ' y)) =
      FractionRing.frobeniusBaseChange p k (FixedField p k)
        (e.lTensor K(p, k) (joined x y)) :=
  frob_pairing N ρ ρ' e (fun R g z => (he R g z).symm) x y

/-- An equivariant map has stable image and kernel. -/
theorem exact_on_kernels {G : CommAlgCat.{0} (FixedField p k) ⥤ GrpCat.{0}}
    (N : GIsocrystal p k G) {V W : Type} [AddCommGroup V] [Module (FixedField p k) V]
    [FiniteDimensional (FixedField p k) V] [AddCommGroup W] [Module (FixedField p k) W]
    [FiniteDimensional (FixedField p k) W] (ρ : AlgebraicGroup.Representation G V)
    (ρ' : AlgebraicGroup.Representation G W) (f : V →ₗ[FixedField p k] W)
    (hf : IsEquivariant ρ ρ' f) :
    N.frob ρ' '' Set.range (f.lTensor K(p, k)) = Set.range (f.lTensor K(p, k)) ∧
      ∀ x, f.lTensor K(p, k) (N.frob ρ x) = 0 ↔ f.lTensor K(p, k) x = 0 :=
  frob_range_ker N ρ ρ' f hf

/-- On a representation with equivariant maps to two others the Frobenius is the pair of
theirs. -/
theorem exact_on_sums {G : CommAlgCat.{0} (FixedField p k) ⥤ GrpCat.{0}}
    (N : GIsocrystal p k G) {U V W : Type} [AddCommGroup U] [Module (FixedField p k) U]
    [FiniteDimensional (FixedField p k) U] [AddCommGroup V] [Module (FixedField p k) V]
    [FiniteDimensional (FixedField p k) V] [AddCommGroup W] [Module (FixedField p k) W]
    [FiniteDimensional (FixedField p k) W] (μ : AlgebraicGroup.Representation G U)
    (ρ : AlgebraicGroup.Representation G V) (ρ' : AlgebraicGroup.Representation G W)
    (a : U →ₗ[FixedField p k] V) (b : U →ₗ[FixedField p k] W)
    (ha : IsEquivariant μ ρ a) (hb : IsEquivariant μ ρ' b) (x : K(p, k) ⊗[FixedField p k] U) :
    (a.lTensor K(p, k) (N.frob μ x), b.lTensor K(p, k) (N.frob μ x)) =
      (N.frob ρ (a.lTensor K(p, k) x), N.frob ρ' (b.lTensor K(p, k) x)) :=
  frob_eq_pair N μ ρ ρ' a b ha hb x

/-- Along a map of group functors `η` isocrystals with structure push forward, the one of `b`
going to the one of `η b`. -/
theorem pushforward_element {G H : CommAlgCat.{0} (FixedField p k) ⥤ GrpCat.{0}} (η : G ⟶ H) :
    ∃ T : GIsocrystal p k G → GIsocrystal p k H,
      ∀ b : G.obj (fieldL p k), T (GIsocrystal.ofElement b) =
        GIsocrystal.ofElement ((η.app (fieldL p k)).hom b) :=
  exists_pushforward η

/-- A natural family of Frobenius maps that respects tensor products already fixes `1 ⊗ 1` on a
trivial line: the unit law is no extra condition. -/
theorem unit_law_forced {G : CommAlgCat.{0} (FixedField p k) ⥤ GrpCat.{0}}
    (frob : FrobFamily G) (natural : IsNatural frob) (tensor : IsMultiplicative frob) :
    ∃ N : GIsocrystal p k G, ∀ {V : Type} [AddCommGroup V] [Module (FixedField p k) V]
      [FiniteDimensional (FixedField p k) V] (ρ : AlgebraicGroup.Representation G V),
      N.frob ρ = frob ρ :=
  ⟨⟨frob, natural, tensor, unit_of_natural_tensor frob natural tensor⟩, fun _ => rfl⟩

/-- For the group of order two the value at the sign character squares to one. -/
theorem sign_value_mul_self (N : GIsocrystal p k (signGroup p k)) :
    signValue p k N * signValue p k N = 1 :=
  signValue_mul_self N

/-- For the group of order two the value `p` at the sign character does not occur. -/
theorem sign_value_ne_prime (N : GIsocrystal p k (signGroup p k)) :
    signValue p k N ≠ (p : K(p, k)) :=
  signValue_ne_p N

/-- For the group of order two both signs occur, so there are two different structures. -/
theorem sign_value_two_examples :
    ∃ N N' : GIsocrystal p k (signGroup p k), signValue p k N = 1 ∧ signValue p k N' = -1 ∧
      signValue p k N ≠ signValue p k N' := by
  refine ⟨GIsocrystal.ofElement (G := signGroup p k) (1 : ℤˣ),
    GIsocrystal.ofElement (G := signGroup p k) (-1 : ℤˣ), ?_, ?_, ?_⟩
  · rw [signValue_ofElement]; simp
  · rw [signValue_ofElement]; simp
  · rw [signValue_ofElement, signValue_ofElement]
    have : CharZero K(p, k) := charZero_fractionRing
    norm_num

/-- On `GL_V`'s standard representation every semilinear bijection of `L ⊗ V` is the Frobenius
of exactly one `b σ`: isocrystals of height `n` give `GL_n`-structures. -/
theorem generalLinear_every_frobenius {V : Type} [AddCommGroup V] [Module (FixedField p k) V]
    [FiniteDimensional (FixedField p k) V]
    (Φ' : (K(p, k) ⊗[FixedField p k] V) ≃ᶠˡ[p, k] (K(p, k) ⊗[FixedField p k] V)) :
    ∃! b : (Module.generalLinearGroupFunctor (FixedField p k) V).obj (fieldL p k),
      (GIsocrystal.ofElement b).frob (standard (FixedField p k) V) = Φ' :=
  existsUnique_frob_standard Φ'

/-- For `GL_V`, two elements are `σ`-conjugate exactly when their isocrystals on the standard
representation are isomorphic. -/
theorem generalLinear_conjugate_iff {V : Type} [AddCommGroup V] [Module (FixedField p k) V]
    [FiniteDimensional (FixedField p k) V]
    (b d : (linearGroup V).obj (fieldL p k)) :
    (Quot.mk _ b : KottwitzSet p k (linearGroup V)) =
        Quot.mk _ d ↔ IsStandardIso b d :=
  kottwitzSet_mk_eq_iff_standard b d

/-- The element `b` of `𝔾ₘ(L)` gives `bⁿ σ` on the character of weight `n`. -/
theorem multiplicative_value (b : K(p, k)ˣ) (n : ℤ) :
    (GIsocrystal.ofElement (G := multiplicative (FixedField p k)) b).frob
      (character (FixedField p k) n) (1 ⊗ₜ 1) = ((b ^ n : K(p, k)ˣ) : K(p, k)) ⊗ₜ 1 := by
  rw [ofElement_frob_tmul, map_one, one_smul]
  exact character_act_one (FixedField p k) n (fieldL p k) b

/-- Every isocrystal with `𝔾ₘ`-structure is `b σ` for exactly one `b`. -/
theorem multiplicative_existsUnique_element
    (N : GIsocrystal p k (multiplicative (FixedField p k))) :
    ∃! b : (multiplicative (FixedField p k)).obj (fieldL p k), ∀ {V : Type} [AddCommGroup V]
      [Module (FixedField p k) V] [FiniteDimensional (FixedField p k) V]
      (ρ : AlgebraicGroup.Representation (multiplicative (FixedField p k)) V),
      N.frob ρ = (GIsocrystal.ofElement b).frob ρ := by
  obtain ⟨b, hb⟩ := exists_eq_ofElement N
  refine ⟨b, fun ρ => hb ρ, fun d hd => ?_⟩
  have h := LinearEquiv.congr_fun
    ((hd (character (FixedField p k) 1)).symm.trans (hb (character (FixedField p k) 1)))
    (1 ⊗ₜ 1)
  rw [multiplicative_value d 1, multiplicative_value b 1, zpow_one, zpow_one] at h
  exact Units.ext (by
    simpa using congrArg (AlgebraTensorModule.rid (FixedField p k) K(p, k) K(p, k)) h)

/-- Isomorphism classes of isocrystals with `𝔾ₘ`-structure are `σ`-conjugacy classes in
`L^×`. -/
theorem multiplicative_isomorphic_iff
    (b d : (multiplicative (FixedField p k)).obj (fieldL p k)) :
    IsIsomorphic (GIsocrystal.ofElement b) (GIsocrystal.ofElement d) ↔
      (Quot.mk _ b : KottwitzSet p k (multiplicative (FixedField p k))) = Quot.mk _ d := by
  refine ⟨fun ⟨θ, hθ, _, _⟩ => mk_eq_of_iso_character (θ (character (FixedField p k) 1))
    fun x => hθ _ x, fun h => ?_⟩
  obtain ⟨θ, h₁, h₂, h₃⟩ := exists_tensorIso_of_mk_eq h
  exact ⟨fun {V} _ _ _ ρ => θ ρ, h₁, fun {V W} _ _ _ _ _ _ ρ ρ' f => h₂ ρ ρ' f,
    fun {V W} _ _ _ _ _ _ ρ ρ' τ => h₃ ρ ρ' τ⟩

/-- Different powers of `p` give isocrystals with `𝔾ₘ`-structure that are not isomorphic. -/
theorem multiplicative_prime_powers_not_isomorphic {m n : ℤ} (hmn : m ≠ n) :
    ¬ IsIsomorphic (GIsocrystal.ofElement (primePower p k m))
      (GIsocrystal.ofElement (primePower p k n)) :=
  fun h => hmn (primePower_mk_injective ((multiplicative_isomorphic_iff _ _).1 h))

/-- For a group functor with commutative values, Kottwitz's set is the quotient group
`G(L) / {g / σ(g)}` of a torus, by the identity on representatives. -/
theorem kottwitzSet_torus (T : CommAlgCat.{0} (FixedField p k) ⥤ CommGrpCat.{0}) :
    ∃ e : KottwitzSet p k (T ⋙ forget₂ CommGrpCat GrpCat) ≃
        AlgebraicTorus.KottwitzSet T (fieldL p k) (frobeniusL p k),
      ∀ b : T.obj (fieldL p k), e (Quot.mk _ b) = QuotientGroup.mk b :=
  exists_kottwitzSet_equiv_torus T

/-- `E_m` has slope `m` and no other. -/
theorem slope_standard (m : ℤ) :
    Isocrystal.slopeSubspace p k (StandardOneDimIsocrystal p k m) m = ⊤ ∧
      ∀ q : ℚ, q ≠ m → Isocrystal.slopeSubspace p k (StandardOneDimIsocrystal p k m) q = ⊥ :=
  ⟨slopeSubspace_standard_self m, fun q hq => slopeSubspace_standardOneDim_eq_bot p k m q hq⟩

/-- The plane with Frobenius `(a, b) ↦ (p σ b, σ a)` is isoclinic of slope one half. -/
theorem slope_half : Isocrystal.slopeSubspace p k (HalfSlope p k) (1 / 2) = ⊤ :=
  slopeSubspace_halfSlope

/-- The plane with Frobenius `(a, b) ↦ (σ a, p σ b)` has its two axes as slope subspaces and no
other slope. -/
theorem slope_mixed :
    (∀ x : MixedSlope p k,
        x ∈ Isocrystal.slopeSubspace p k (MixedSlope p k) 0 ↔ x.2 = 0) ∧
      (∀ x : MixedSlope p k,
        x ∈ Isocrystal.slopeSubspace p k (MixedSlope p k) 1 ↔ x.1 = 0) ∧
      ∀ q : ℚ, q ≠ 0 → q ≠ 1 → Isocrystal.slopeSubspace p k (MixedSlope p k) q = ⊥ :=
  slopeSubspace_mixedSlope

/-- The twist by one of the unit isocrystal has slope `-1`, not `1`. -/
theorem slope_twist_unit :
    Isocrystal.slopeSubspace p k (Isocrystal.TateTwist 1 (StandardOneDimIsocrystal p k 0)) (-1) =
        ⊤ ∧
      Isocrystal.slopeSubspace p k (Isocrystal.TateTwist 1 (StandardOneDimIsocrystal p k 0)) 1 =
        ⊥ :=
  slopeSubspace_tateTwist_one_standard_zero

/-- A twist by `n` takes an eigenvalue `p^m` of the Frobenius to `p^(m - n)`. -/
theorem twist_eigenvalue (V : Type) [AddCommGroup V] [WittVector.Isocrystal p k V] (m n : ℤ)
    (v : V) (hv : Φ(p, k) v = (p : K(p, k)) ^ m • v) :
    @id V ((Φ(p, k) : Isocrystal.TateTwist n V ≃ᶠˡ[p, k] Isocrystal.TateTwist n V)
        (@id (Isocrystal.TateTwist n V) v)) = (p : K(p, k)) ^ (m - n) • v := by
  change (p : K(p, k)) ^ (-n) • Φ(p, k) v = _
  rw [hv, smul_smul, ← zpow_add₀ (FractionRing.p_nonzero p k), neg_add_eq_sub]

/-- A twist keeps the height. -/
theorem height_twist (V : Type) [AddCommGroup V] [WittVector.Isocrystal p k V] (n : ℤ) :
    Isocrystal.height p k (Isocrystal.TateTwist n V) = Isocrystal.height p k V :=
  height_tateTwist n

/-- Representations of an isocrystal with `G`-structure are over `ℚ_p`, the fixed field of `σ`. -/
theorem fixed_field_padic : Nonempty (ℚ_[p] ≃+* FractionRing.frobeniusFixedField p k) :=
  nonempty_ringEquiv_padic p k

/-- On the unit representation the vectors that the Frobenius of an isocrystal with `G`-structure
fixes are exactly those of `ℚ_p`. -/
theorem frob_fixed_padic {G : CommAlgCat.{0} (FixedField p k) ⥤ GrpCat.{0}}
    (N : GIsocrystal p k G) :
    ∃ ι : ℚ_[p] →+* K(p, k), ∀ c : K(p, k),
      N.frob (trivialRepresentation (FixedField p k) G (FixedField p k)) (c ⊗ₜ 1) = c ⊗ₜ 1 ↔
        c ∈ ι.range := by
  refine ⟨padicToFraction p k, fun c => ?_⟩
  rw [frob_eq_baseChange_of_trivial N _ (fun _ => rfl)]
  change φ(p, k) c ⊗ₜ[FixedField p k] (1 : FixedField p k) = c ⊗ₜ 1 ↔ _
  refine ⟨fun h => exists_padic_of_frobenius_eq ?_, ?_⟩
  · simpa using congrArg (AlgebraTensorModule.rid (FixedField p k) K(p, k) K(p, k)) h
  · rintro ⟨x, rfl⟩
    rw [frobenius_padicToFraction]

/-- The isocrystal of an element and a representation has the dimension as its height. -/
theorem height_element {G : CommAlgCat.{0} (FixedField p k) ⥤ GrpCat.{0}}
    (b : G.obj (fieldL p k)) {V : Type} [AddCommGroup V] [Module (FixedField p k) V]
    (ρ : AlgebraicGroup.Representation G V) :
    Isocrystal.height p k (IsocrystalOfElement b ρ) = Module.finrank (FixedField p k) V :=
  height_isocrystalOfElement b ρ

/-- The slope morphism of `p^m` in the character of weight `n` is `n m`. -/
theorem slopeMorphism_prime_power (m n : ℤ) :
    GIsocrystal.slopeMorphism (primePower p k m) (character (FixedField p k) n) (n * m : ℤ) = ⊤ ∧
      ∀ q : ℚ, q ≠ (n * m : ℤ) →
        GIsocrystal.slopeMorphism (primePower p k m) (character (FixedField p k) n) q = ⊥ :=
  slopeMorphism_primePower_character m n

/-- The slope morphism depends on the class in `B(G)` alone, up to a linear bijection. -/
theorem slopeMorphism_class {G : CommAlgCat.{0} (FixedField p k) ⥤ GrpCat.{0}}
    {b d : G.obj (fieldL p k)} (h : (Quot.mk _ b : KottwitzSet p k G) = Quot.mk _ d) {V : Type}
    [AddCommGroup V] [Module (FixedField p k) V] (ρ : AlgebraicGroup.Representation G V) :
    ∃ e : IsocrystalOfElement b ρ ≃ₗ[K(p, k)] IsocrystalOfElement d ρ, ∀ (q : ℚ) (x),
      e x ∈ GIsocrystal.slopeMorphism d ρ q ↔ x ∈ GIsocrystal.slopeMorphism b ρ q :=
  exists_equiv_slopeMorphism h ρ

end Isocrystal

section Cocharacter

variable {ι M N Γ : Type} [AddCommGroup M] [AddCommGroup N] [Group Γ]

/-- Coroots go to zero and the image does not see the action of `Γ`. -/
theorem cocharacter_image_relations (P : RootPairing ι ℤ M N) (ρ : Representation ℤ Γ N) (i : ι)
    (γ : Γ) (μ : N) :
    P.cocharacterImage ρ (P.coroot i) = 0 ∧
      P.cocharacterImage ρ (ρ γ μ) = P.cocharacterImage ρ μ :=
  ⟨cocharacterImage_coroot P ρ i, cocharacterImage_apply P ρ γ μ⟩

/-- For a torus with trivial action the image loses nothing. -/
theorem cocharacter_image_torus (P : RootPairing ι ℤ M N) [IsEmpty ι] (ρ : Representation ℤ Γ N)
    (hρ : ∀ γ μ, ρ γ μ = μ) : Function.Injective (P.cocharacterImage ρ) :=
  cocharacterImage_injective_of_torus P ρ hρ

/-- For `PGL₂` the image of the minuscule cocharacter is not zero and twice it is. -/
theorem cocharacter_image_torsion :
    pglTwo.cocharacterImage (Representation.trivial ℤ Unit ℤ) 1 ≠ 0 ∧
      pglTwo.cocharacterImage (Representation.trivial ℤ Unit ℤ) 2 = 0 :=
  cocharacterImage_pglTwo

end Cocharacter

section AlgClosed

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [CharP k p] [IsAlgClosed k]

/-- Over an algebraically closed field every isocrystal with `𝔾ₘ`-structure is isomorphic to that
of exactly one power of `p`. -/
theorem multiplicative_classification (N : GIsocrystal p k (multiplicative (FixedField p k))) :
    ∃! n : ℤ, IsIsomorphic N (GIsocrystal.ofElement (primePower p k n)) := by
  obtain ⟨b, hb⟩ := exists_eq_ofElement N
  have key : ∀ n : ℤ, IsIsomorphic N (GIsocrystal.ofElement (primePower p k n)) ↔
      IsIsomorphic (GIsocrystal.ofElement b) (GIsocrystal.ofElement (primePower p k n)) := by
    intro n
    simp only [IsIsomorphic, hb]
  obtain ⟨n, hn⟩ := (primePower_mk_bijective (p := p) (k := k)).2 (Quot.mk _ b)
  refine ⟨n, (key n).2 ((multiplicative_isomorphic_iff _ _).2 hn.symm), fun m hm => ?_⟩
  have h := (multiplicative_isomorphic_iff _ _).1 ((key m).1 hm)
  exact primePower_mk_injective (h.symm.trans hn.symm)

end AlgClosed

end KottwitzSanity

end
