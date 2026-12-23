import Canon.RepresentationTheory.GeometricLanglands.LoopGroup.Action
import Mathlib.Algebra.DualNumber
import Mathlib.Algebra.Polynomial.Derivation
import Mathlib.Algebra.Polynomial.Div
import Mathlib.CategoryTheory.Adjunction.Limits
import Mathlib.CategoryTheory.Functor.OfSequence
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Terminal
import Mathlib.Data.Fintype.Perm
import Mathlib.CategoryTheory.Filtered.Basic
import Mathlib.CategoryTheory.Limits.Shapes.IsTerminal
import Mathlib.CategoryTheory.SingleObj
import Mathlib.Algebra.Category.ModuleCat.Basic

noncomputable section

open CategoryTheory MonoidalCategory Limits AlgebraicGeometry Polynomial

attribute [local instance] endofunctorMonoidalCategory

namespace LoopGroupActionSanity

universe v w

/-- The test algebra `ℚ`. -/
abbrev R₀ : CommAlgCat.{0} ℚ := CommAlgCat.of ℚ ℚ

/-- The constant group prestack `Γ`. -/
abbrev constGrp (Γ : Type) [Group Γ] : CommAlgCat.{0} ℚ ⥤ GrpCat.{0} :=
  (Functor.const _).obj (GrpCat.of Γ)

/-- The constant family of categories `C`. -/
abbrev constCat (C : Type) [Category.{0} C] : CommAlgCat.{0} ℚ ⥤ Cat.{0, 0} :=
  (Functor.const _).obj (Cat.of C)

/-- Right translation `x · g = x * g` on `Discrete Γ`. -/
def transl (Γ : Type) [Group Γ] : Discrete Γ ⥤ (Discrete Γ ⥤ Discrete Γ) :=
  Discrete.functor fun g => Discrete.functor fun x => ⟨x * g⟩

/-- Right translation is monoidal. -/
def translCore (Γ : Type) [Group Γ] : (transl Γ).CoreMonoidal where
  εIso := Discrete.natIso fun x => Discrete.eqToIso (mul_one x.as).symm
  μIso g h := Discrete.natIso fun x => Discrete.eqToIso (mul_assoc x.as g.as h.as)
  μIso_hom_natural_left _ _ := NatTrans.ext (funext fun _ => Subsingleton.elim _ _)
  μIso_hom_natural_right _ _ := NatTrans.ext (funext fun _ => Subsingleton.elim _ _)
  associativity _ _ _ := NatTrans.ext (funext fun _ => Subsingleton.elim _ _)
  left_unitality _ := NatTrans.ext (funext fun _ => Subsingleton.elim _ _)
  right_unitality _ := NatTrans.ext (funext fun _ => Subsingleton.elim _ _)

/-- The right-translation action of the constant prestack `Γ` on `Discrete Γ`. -/
def translAction (Γ : Type) [Group Γ] :
    GroupPrestack.CategoryAction (constGrp Γ) (constCat (Discrete Γ)) where
  act _ := transl Γ
  monoidal _ := (translCore Γ).toMonoidal
  baseChange _ _ := Iso.refl _
  baseChange_id _ _ _ := @Subsingleton.elim _ (Discrete.instSubsingletonDiscreteHom _ _) _ _
  baseChange_comp _ _ _ _ := @Subsingleton.elim _ (Discrete.instSubsingletonDiscreteHom _ _) _ _
  baseChange_ε _ _ := @Subsingleton.elim _ (Discrete.instSubsingletonDiscreteHom _ _) _ _
  baseChange_μ _ _ _ _ := @Subsingleton.elim _ (Discrete.instSubsingletonDiscreteHom _ _) _ _

/-- The same, as a strong action (the de Rham prestack of a constant group is constant). -/
def translStrong (Γ : Type) [Group Γ] :
    GroupPrestack.StrongAction (constGrp Γ) (constCat (Discrete Γ)) where
  act _ := transl Γ
  monoidal _ := (translCore Γ).toMonoidal
  baseChange _ _ := Iso.refl _
  baseChange_id _ _ _ := @Subsingleton.elim _ (Discrete.instSubsingletonDiscreteHom _ _) _ _
  baseChange_comp _ _ _ _ := @Subsingleton.elim _ (Discrete.instSubsingletonDiscreteHom _ _) _ _
  baseChange_ε _ _ := @Subsingleton.elim _ (Discrete.instSubsingletonDiscreteHom _ _) _ _
  baseChange_μ _ _ _ _ := @Subsingleton.elim _ (Discrete.instSubsingletonDiscreteHom _ _) _ _

/-- The symmetric group `S₃`. -/
abbrev S3 : Type := Equiv.Perm (Fin 3)

/-- The right-translation action of the constant group prestack `S₃` on `Discrete S₃`, a
nondegenerate `G`-category: `x · g = x g`, `act(1) = id`, `act(gh) = act(g) ⋙ act(h)`. Catalogue: rt-def-g-mod-categories-acted-group-prestack-g. -/
def translS3 : GroupPrestack.CategoryAction (constGrp S3) (constCat (Discrete S3)) :=
  translAction S3

/-- Left multiplication `x ↦ c x` as a permutation of `Γ`. -/
def mulLeftPerm (Γ : Type) [Group Γ] (c : Γ) : Γ ≃ Γ :=
  ⟨(c * ·), (c⁻¹ * ·), fun x => inv_mul_cancel_left c x, fun x => mul_inv_cancel_left c x⟩

/-- Left multiplication on `Discrete Γ` (an equivalence, hence continuous). -/
abbrev mulLeftFun (Γ : Type) [Group Γ] (c : Γ) : Discrete Γ ⥤ Discrete Γ :=
  (Discrete.equivalence (mulLeftPerm Γ c)).functor

/-- Left multiplication by `c` is equivariant for right translation, `c (x g) = (c x) g`. -/
def mulLeftEquivariant (Γ : Type) [Group Γ] (c : Γ) :
    GroupPrestack.EquivariantFunctor (translAction Γ) (translAction Γ) where
  func _ := mulLeftFun Γ c
  continuous _ := Adjunction.isEquivalence_preservesColimits (mulLeftFun Γ c)
  baseChange _ := Iso.refl _
  baseChange_id _ _ := @Subsingleton.elim _ (Discrete.instSubsingletonDiscreteHom _ _) _ _
  baseChange_comp _ _ _ := @Subsingleton.elim _ (Discrete.instSubsingletonDiscreteHom _ _) _ _
  equiv _ g := Discrete.natIso fun x => Discrete.eqToIso (mul_assoc c x.as g)
  equiv_one _ _ := @Subsingleton.elim _ (Discrete.instSubsingletonDiscreteHom _ _) _ _
  equiv_mul _ _ _ _ := @Subsingleton.elim _ (Discrete.instSubsingletonDiscreteHom _ _) _ _
  equiv_baseChange _ _ _ := @Subsingleton.elim _ (Discrete.instSubsingletonDiscreteHom _ _) _ _

/-- Left multiplication by the transposition `(0 1)` on `S₃`, an object of `Hom_G(C, C)` for the
right-translation action that is not the identity functor.
Catalogue: rt-def-rep-hom-g. -/
def mulLeftS3 : GroupPrestack.EquivariantFunctor translS3 translS3 :=
  mulLeftEquivariant S3 (Equiv.swap 0 1)

/-- The unit object of `Rep(ℤ/2)`, the identity functor with trivial equivariance. -/
def trivialRep : GroupPrestack.Rep (constGrp (Multiplicative (ZMod 2))) (constCat Bool) where
  func _ := 𝟭 _
  baseChange _ := Iso.refl _
  baseChange_id _ _ := ULift.ext _ _ (Subsingleton.elim _ _)
  baseChange_comp _ _ _ := ULift.ext _ _ (Subsingleton.elim _ _)
  equiv _ _ := Iso.refl _
  equiv_one _ _ := rfl
  equiv_mul _ _ _ _ := rfl
  equiv_baseChange _ _ _ := ULift.ext _ _ (Subsingleton.elim _ _)

/-- A single ideal is a directed system of ideals. -/
theorem directedOn_singleton_ideal {O : Type} [CommRing O] (I : Ideal O) :
    DirectedOn (· ≥ ·) ({I} : Set (Ideal O)) :=
  directedOn_singleton I

/-- All ideals form a directed system (`I₁ ∩ I₂`). -/
theorem directedOn_univ_ideal {O : Type} [CommRing O] :
    DirectedOn (· ≥ ·) (Set.univ : Set (Ideal O)) :=
  fun I₁ _ I₂ _ => ⟨I₁ ⊓ I₂, trivial, inf_le_left, inf_le_right⟩

/-- The empty system of ideals is directed. -/
theorem directedOn_empty_ideal {O : Type} [CommRing O] :
    DirectedOn (· ≥ ·) (∅ : Set (Ideal O)) :=
  fun _ h => h.elim

/-- When `0 = I_Y` for some `Y` (`GR` itself is a stage), every derivation is
continuous. -/
theorem mem_continuousDerivations_of_bot_mem {k O : Type} [CommRing k] [CommRing O] [Algebra k O]
    {𝓘 : Set (Ideal O)} (h𝓘 : DirectedOn (· ≥ ·) 𝓘) (hbot : ⊥ ∈ 𝓘) (ξ : Derivation k O O) :
    ξ ∈ IndAffine.continuousDerivations k 𝓘 h𝓘 :=
  fun I _ => ⟨⊥, hbot, fun f hf => by
    rw [Ideal.mem_bot.mp hf, map_zero]; exact I.zero_mem⟩

/-- The point `GR = Spec ℚ`, `P = ℚ`, zero action: the degenerate right `D`-module. Catalogue: rt-def-d-modules-gr-sheaves-right-d-modules-via-continuous-action-d. -/
def pointAction :
    IndAffine.ContinuousRightDerAction ℚ ℚ {⊥} (directedOn_singleton_ideal ⊥) ℚ where
  supported _ := ⟨⊥, rfl, fun a ha => by rw [Ideal.mem_bot.mp ha, zero_smul]⟩
  act := 0
  act_smul _ _ _ := by simp
  smul_act p f ξ := by
    have : (ξ : Derivation ℚ ℚ ℚ) f = 0 := by
      simpa using (ξ : Derivation ℚ ℚ ℚ).map_algebraMap f
    simp [this]
  act_lie _ _ _ := by simp
  continuous _ := ⟨⊥, rfl, fun _ _ => by simp⟩

/-- A `ℚ`-derivation of `ℚ[X]` is `ξ(X) ∂`, `ξ(f) = f' ξ(X)`. -/
lemma derivation_apply_eq (ξ : Derivation ℚ ℚ[X] ℚ[X]) (f : ℚ[X]) :
    ξ f = derivative f * ξ X := by
  have h : ξ = Polynomial.mkDerivation ℚ (ξ X) := Polynomial.derivation_ext (by simp)
  conv_lhs => rw [h]
  rw [Polynomial.mkDerivation_apply, smul_eq_mul]

/-- The right action of vector fields (in a Lie subalgebra `L`) on top forms of `𝔸¹`,
`g dx ↦ -Lie_ξ(g dx)`: `p · ξ = -(ξ(X) p)'`. -/
def omegaAct (L : LieSubalgebra ℚ (Derivation ℚ ℚ[X] ℚ[X])) : ℚ[X] →+ L →+ ℚ[X] :=
  AddMonoidHom.mk' (fun p => AddMonoidHom.mk'
    (fun ξ => -derivative ((ξ : Derivation ℚ ℚ[X] ℚ[X]) X * p))
    (fun ξ η => by simp only [AddMemClass.coe_add, Derivation.add_apply, add_mul,
      derivative_add]; abel))
    (fun p q => by ext ξ; simp only [AddMonoidHom.mk'_apply, AddMonoidHom.add_apply, mul_add,
      derivative_add, neg_add])

/-- The canonical right `D`-module `ω` of top forms on the affine line `GR = 𝔸¹ = Spec ℚ[X]`
(presented by all its closed subschemes, among them `𝔸¹` itself): `P = ℚ[X] ≅ Ω¹`,
`g dx · ξ = -Lie_ξ(g dx) = -(ξ(X) g)' dx`. The standard model of the notion's characterisation.
Catalogue: rt-def-d-modules-gr-sheaves-right-d-modules-via-continuous-action-d. -/
def omegaLine :
    IndAffine.ContinuousRightDerAction ℚ ℚ[X] Set.univ directedOn_univ_ideal ℚ[X] where
  supported _ := ⟨⊥, trivial, fun a ha => by rw [Ideal.mem_bot.mp ha, zero_smul]⟩
  act := omegaAct _
  act_smul p f ξ := by
    simp only [omegaAct, AddMonoidHom.mk'_apply, Derivation.smul_apply, smul_eq_mul]
    ring_nf
  smul_act p f ξ := by
    simp only [omegaAct, AddMonoidHom.mk'_apply, smul_eq_mul, derivation_apply_eq _ f,
      derivative_mul]
    ring
  act_lie p ξ η := by
    simp only [omegaAct, AddMonoidHom.mk'_apply, LieSubalgebra.coe_bracket,
      Derivation.commutator_apply,
      derivation_apply_eq (ξ : Derivation ℚ ℚ[X] ℚ[X]) ((η : Derivation ℚ ℚ[X] ℚ[X]) X),
      derivation_apply_eq (η : Derivation ℚ ℚ[X] ℚ[X]) ((ξ : Derivation ℚ ℚ[X] ℚ[X]) X),
      derivative_mul, derivative_neg,
      derivative_add, derivative_sub]
    ring
  continuous _ := ⟨⊥, trivial, fun ξ hξ => by
    simp [omegaAct, Ideal.mem_bot.mp (hξ X)]⟩

/-- `n ↦ Discrete (Fin n)` along `Fin.castSucc`. -/
def finDiag : ℕ ⥤ Cat.{0, 0} :=
  Functor.ofSequence (X := fun n => Cat.of (Discrete (Fin n)))
    fun n => (Discrete.functor fun i : Fin n => (⟨i.castSucc⟩ : Discrete (Fin (n + 1)))).toCatHom

/-- `pt → Bool` picking `true`. -/
abbrev pickTrue : Discrete PUnit.{1} ⥤ Bool := (Functor.const _).obj true

/-- `pt → Bool` picking `false`. -/
abbrev pickFalse : Discrete PUnit.{1} ⥤ Bool := (Functor.const _).obj false

/-- The constant family `SingleObj (ℤ/3)`: one object with automorphism group `ℤ/3`. -/
abbrev cyc3 : CommAlgCat.{0} ℚ ⥤ Cat.{0, 0} := constCat (SingleObj (Multiplicative (ZMod 3)))

/-- An `eqToHom` in `SingleObj M` is the unit of `M`. -/
theorem eqToHom_singleObj {M : Type} [Monoid M] {a b : SingleObj M} (p : a = b) :
    (eqToHom p : M) = 1 := by
  cases p; rfl

lemma not_essImage_pickTrue_false : ¬ pickTrue.essImage false := by
  rintro ⟨_, ⟨e⟩⟩
  have h : (true : Bool) ≤ false := e.hom.down.down
  exact absurd h (by decide)

/-- In a `G`-category on a discrete family, `act` is a right action on objects:
`(x · g) · h = x · (gh)`. Catalogue: rt-def-g-mod-categories-acted-group-prestack-g. -/
theorem categoryAction_obj_mul {Γ X : Type} [Group Γ]
    (a : GroupPrestack.CategoryAction (constGrp Γ) (constCat (Discrete X))) (g h : Γ) (x : X) :
    (((a.act R₀).obj ⟨h⟩).obj (((a.act R₀).obj ⟨g⟩).obj ⟨x⟩)).as =
      (((a.act R₀).obj ⟨g * h⟩).obj ⟨x⟩).as :=
  Discrete.eq_of_hom ((Functor.Monoidal.μIso (a.act R₀) ⟨g⟩ ⟨h⟩).hom.app ⟨x⟩)

/-- Left translation `x ↦ g x` of `S₃` on itself is not a `G`-category (it is a left action).
Catalogue: rt-def-g-mod-categories-acted-group-prestack-g. -/
theorem leftTranslation_not_categoryAction :
    ¬ ∃ a : GroupPrestack.CategoryAction (constGrp (Equiv.Perm (Fin 3)))
        (constCat (Discrete (Equiv.Perm (Fin 3)))),
      ∀ g x : Equiv.Perm (Fin 3), ((a.act R₀).obj ⟨g⟩).obj ⟨x⟩ = ⟨g * x⟩ := by
  rintro ⟨a, ha⟩
  have e := categoryAction_obj_mul a (Equiv.swap 0 1) (Equiv.swap 1 2) 1
  rw [ha, ha, ha] at e
  exact absurd e (by decide)

/-- The constant functors at `true` on `Bool` are no action: `act(1) ≅ id` fails (they are a lax
one). Catalogue: rt-def-g-mod-categories-acted-group-prestack-g. -/
theorem constTrue_not_categoryAction :
    ¬ ∃ a : GroupPrestack.CategoryAction (constGrp (Multiplicative (ZMod 2))) (constCat Bool),
      ∀ g x, ((a.act R₀).obj ⟨g⟩).obj x = true := by
  rintro ⟨a, ha⟩
  have h := ((Functor.Monoidal.εIso (a.act R₀)).inv.app false).down.down
  rw [show ((a.act R₀).obj (𝟙_ _)).obj false = true from ha 1 false] at h
  have h2 : (true : Bool) ≤ false := h
  exact absurd h2 (by decide)

/-- Translation by the transposition `(0 1)` of `S₃` moves `1`: the action is not the trivial one.
Catalogue: rt-def-g-mod-categories-acted-group-prestack-g. -/
theorem translAction_moves :
    (((translAction (Equiv.Perm (Fin 3))).act R₀).obj ⟨Equiv.swap 0 1⟩).obj ⟨1⟩ ≠
      ⟨1⟩ := fun h => absurd (congrArg Discrete.as h) (by decide)

/-- The trivial action fixes every object. Catalogue: rt-def-rep-hom-g. -/
theorem trivial_act_obj (g : Multiplicative (ZMod 2)) (x : Bool) :
    (((GroupPrestack.CategoryAction.trivial (constGrp (Multiplicative (ZMod 2)))
      (constCat Bool)).act R₀).obj ⟨g⟩).obj x =
      x := rfl

/-- Restriction along the identity keeps translation by `(0 1)` nontrivial.
Catalogue: rt-def-l-mod-s-modules-arc-lie-algebra. -/
theorem restrict_transl_moves :
    (((GroupPrestack.CategoryAction.restrict (𝟙 _) (translAction (Equiv.Perm (Fin 3)))).act
      R₀).obj ⟨Equiv.swap 0 1⟩).obj ⟨1⟩ ≠ ⟨1⟩ :=
  fun h => absurd (congrArg Discrete.as h) (by decide)

/-- `Rep(G)` consists of continuous functors: the constant functor at `true` on `Bool` (which does
not preserve the initial object) underlies no object of `Rep(ℤ/2)`. Catalogue: rt-def-rep-hom-g. -/
theorem constTrue_not_rep :
    ¬ ∃ Φ : GroupPrestack.Rep (constGrp (Multiplicative (ZMod 2))) (constCat Bool),
      Φ.func R₀ = (Functor.const Bool).obj true := by
  rintro ⟨Φ, hΦ⟩
  have hi : IsInitial ((Φ.func R₀).obj false) :=
    IsInitial.isInitialObj (Φ.func R₀) false (by exact (isInitialBot : IsInitial (⊥ : Bool)))
  have hle : (show Bool from (Φ.func R₀).obj false) ≤ false := (hi.to false).down.down
  have h2 : (Φ.func R₀).obj false = true := by rw [hΦ]; rfl
  rw [h2] at hle
  exact absurd hle (by decide)

/-- The reduction kills `ε` in the dual numbers: `ℚ[ε]_red = ℚ`.
Catalogue: rt-def-strong-action-group-scheme-category. -/
theorem toReduction_eps :
    ((CommAlgCat.toReduction ℚ).app (CommAlgCat.of ℚ (DualNumber ℚ))).hom DualNumber.eps = 0 := by
  show Ideal.Quotient.mkₐ ℚ (nilradical (DualNumber ℚ)) DualNumber.eps = 0
  rw [Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]
  exact mem_nilradical.mpr ⟨2, by rw [pow_two]; exact DualNumber.eps_mul_eps⟩

/-- A strong action of `K` is an action of `R ↦ K(R_red)`, not of `K`.
Catalogue: rt-def-strong-action-group-scheme-category. -/
theorem strongAction_eq_deRham (K : CommAlgCat.{0} ℚ ⥤ GrpCat.{0})
    (F : CommAlgCat.{0} ℚ ⥤ Cat.{0, 0}) :
    GroupPrestack.StrongAction K F =
      GroupPrestack.CategoryAction (CommAlgCat.nilradicalReduction ℚ ⋙ K) F :=
  rfl

/-- Translation by `(0 1)` in `S₃`, as a strong action, moves `1`.
Catalogue: rt-def-strong-action-group-scheme-category. -/
theorem translStrong_moves :
    (((translStrong (Equiv.Perm (Fin 3))).act R₀).obj ⟨Equiv.swap 0 1⟩).obj ⟨1⟩ ≠
      ⟨1⟩ := fun h => absurd (congrArg Discrete.as h) (by decide)

/-- On discrete families an object of `Hom_G` is equivariant on objects, `Φ(x) · g = Φ(x · g)`:
fails for a `Hom_G` that forgets the equivariance isomorphisms. Catalogue: rt-def-rep-hom-g. -/
theorem equivariantFunctor_obj {Γ X Y : Type} [Group Γ]
    {a : GroupPrestack.CategoryAction (constGrp Γ) (constCat (Discrete X))}
    {b : GroupPrestack.CategoryAction (constGrp Γ) (constCat (Discrete Y))}
    (Φ : GroupPrestack.EquivariantFunctor a b) (g : Γ) (x : X) :
    (((b.act R₀).obj ⟨g⟩).obj ((Φ.func R₀).obj ⟨x⟩)).as =
      ((Φ.func R₀).obj (((a.act R₀).obj ⟨g⟩).obj ⟨x⟩)).as :=
  Discrete.eq_of_hom ((Φ.equiv R₀ g).hom.app ⟨x⟩)

/-- Right multiplication by `(0 1)` on `S₃` is not equivariant for right translation
(`x (0 1) (1 2) ≠ x (1 2) (0 1)`): fails for a `Hom_G` that forgets equivariance, or one that
mixes up left and right actions. Catalogue: rt-def-rep-hom-g. -/
theorem mulRight_not_equivariant :
    ¬ ∃ Φ : GroupPrestack.EquivariantFunctor translS3 translS3,
      ∀ x : Discrete S3, (Φ.func R₀).obj x = ⟨x.as * Equiv.swap 0 1⟩ := by
  rintro ⟨Φ, hΦ⟩
  have e : ((Φ.func R₀).obj ⟨1⟩).as * Equiv.swap 1 2 =
      ((Φ.func R₀).obj ⟨1 * Equiv.swap 1 2⟩).as :=
    equivariantFunctor_obj Φ (Equiv.swap 1 2) 1
  rw [hΦ, hΦ] at e
  exact absurd e (by decide)

/-- Left multiplication by `(0 1)` is a nontrivial object of `Hom_G(C, C)`: it moves `1`.
Catalogue: rt-def-rep-hom-g. -/
theorem mulLeftS3_moves : (mulLeftS3.func R₀).obj ⟨1⟩ ≠ ⟨1⟩ := by
  intro h'
  have h : ((mulLeftS3.func R₀).obj ⟨1⟩).as = Equiv.swap 0 1 * 1 := rfl
  rw [h', mul_one] at h
  exact absurd h (by decide)

/-- The right `D`-module Leibniz rule in the form `(f p) · ξ = f (p · ξ) - ξ(f) p`: fails under
the left-module rule `ξ(f p) = f ξ(p) + ξ(f) p` (the wrong sign).
Catalogue: rt-def-d-modules-gr-sheaves-right-d-modules-via-continuous-action-d. -/
theorem rightDerAction_act_smul_left {k O P : Type} [CommRing k] [CommRing O] [Algebra k O]
    {𝓘 : Set (Ideal O)} {h𝓘 : DirectedOn (· ≥ ·) 𝓘} [AddCommGroup P] [Module O P]
    (a : IndAffine.ContinuousRightDerAction k O 𝓘 h𝓘 P) (p : P) (f : O)
    (ξ : IndAffine.continuousDerivations k 𝓘 h𝓘) :
    a.act (f • p) ξ = f • a.act p ξ - (ξ : Derivation k O O) f • p := by
  rw [a.smul_act, add_sub_cancel_right]

/-- `M(GR)` for `GR = ⋃ₙ Yₙ`, `M(Yₙ) = Discrete (Fin n)`, is nonempty although `M(Y₀)` is empty
(a limit would be empty). Catalogue: rt-def-abstract-category-m-d-modules-affine-grassmannian. -/
theorem abstractDModules_nonempty : Nonempty (AffineGrassmannian.abstractDModules finDiag) :=
  ⟨(colimit.ι finDiag 1).toFunctor.obj ⟨0⟩⟩

/-- `M(GR)` is Mathlib's colimit in `Cat` (not one stage `M(Y)`, not the limit).
Catalogue: rt-def-abstract-category-m-d-modules-affine-grassmannian. -/
theorem abstractDModules_eq_colimit :
    AffineGrassmannian.abstractDModules finDiag = Limits.colimit finDiag := rfl

/-- The monodromic subcategory generated by `true ∈ Bool` contains `false` (the empty colimit),
which is not in the essential image. Catalogue: rt-def-monodromic-subcategory-d-mod-mon. -/
theorem monodromic_false :
    AffineGrassmannian.monodromic pickTrue false ∧ ¬ pickTrue.essImage false :=
  ⟨ObjectProperty.colimitsClosure.of_colimitPresentation (a := Cat.of (Discrete PEmpty))
    { diag := Functor.empty _, ι := (asEmptyCocone false).ι, isColimit := isInitialBot }
    (fun j => PEmpty.elim (Discrete.as j)), not_essImage_pickTrue_false⟩

/-- The monodromic subcategory is Mathlib's colimit closure of the essential image.
Catalogue: rt-def-monodromic-subcategory-d-mod-mon. -/
theorem monodromic_eq_colimitsClosure :
    AffineGrassmannian.monodromic pickTrue =
      ObjectProperty.colimitsClosure pickTrue.essImage (fun J : Cat.{0, 0} => (J : Type)) := rfl

/-- The left action `p · ξ = ξ(p)` of derivations on `ℚ[X]` is not a right action:
`X · (1 · ∂) = 0 ≠ 2 = (X · 1) · ∂ + ∂(X) · 1`.
Catalogue: rt-def-d-modules-gr-sheaves-right-d-modules-via-continuous-action-d. -/
theorem leftAction_not_right :
    ¬ ∃ a : IndAffine.ContinuousRightDerAction ℚ ℚ[X] {⊥} (directedOn_singleton_ideal ⊥) ℚ[X],
      ∀ p ξ, a.act p ξ = (ξ : Derivation ℚ ℚ[X] ℚ[X]) p := by
  rintro ⟨a, ha⟩
  have h := a.smul_act 1 X ⟨Polynomial.mkDerivation ℚ (1 : ℚ[X]),
    mem_continuousDerivations_of_bot_mem (directedOn_singleton_ideal ⊥)
      (Set.mem_singleton ⊥) _⟩
  simp only [ha, smul_eq_mul, mul_one, Derivation.map_one_eq_zero, mul_zero,
    Polynomial.mkDerivation_X] at h
  norm_num at h

/-- Under the weak action underlying a strong one, an element of `K(R)` dying in `K(R_red)` acts
by a functor isomorphic to the identity: fails for `StrongAction K F := CategoryAction K F`.
Catalogue: rt-def-strong-action-group-scheme-category. -/
theorem strongAction_kernel_acts_trivially {B : Type} [CommRing B]
    {K : CommAlgCat.{0} B ⥤ GrpCat.{0}} {F : CommAlgCat.{0} B ⥤ Cat.{0, 0}}
    (s : GroupPrestack.StrongAction K F) (R : CommAlgCat.{0} B) (g : K.obj R)
    (hg : (K.map ((CommAlgCat.toReduction B).app R)).hom g = 1) :
    Nonempty (((GroupPrestack.CategoryAction.restrict ((Functor.leftUnitor K).inv ≫
      Functor.whiskerRight (CommAlgCat.toReduction B) K) s).act R).obj ⟨g⟩ ≅ 𝟭 _) := by
  have h : (((Functor.leftUnitor K).inv ≫
      Functor.whiskerRight (CommAlgCat.toReduction B) K).app R).hom g = 1 := by simpa using hg
  change Nonempty ((s.act R).obj ⟨_⟩ ≅ _)
  rw [h]
  exact ⟨(Functor.Monoidal.εIso (s.act R)).symm⟩

/-- In `Rep(ℤ/2)` on `SingleObj (ℤ/3)` (nontrivial automorphisms) every `θ_g` squares to the
identity, by `θ_{gh} = θ_g θ_h` and `θ_1 = id`: fails for `Hom_G` without `equiv_mul` (then
`θ_g` may be a generator of `ℤ/3`). Catalogue: rt-def-rep-hom-g. -/
theorem rep_theta_sq (ρ : GroupPrestack.Rep (constGrp (Multiplicative (ZMod 2))) cyc3)
    (g : Multiplicative (ZMod 2)) (X : cyc3.obj R₀) :
    (ρ.equiv R₀ g).hom.app X ≫ (ρ.equiv R₀ g).hom.app X = 𝟙 _ := by
  have hm := ρ.equiv_mul R₀ g g X
  change 𝟙 _ ≫ (ρ.equiv R₀ (g * g)).hom.app X =
    (ρ.equiv R₀ g).hom.app X ≫ (ρ.equiv R₀ g).hom.app X ≫ (ρ.func R₀).map (𝟙 _) at hm
  have h1 := ρ.equiv_one R₀ X
  change 𝟙 _ ≫ (ρ.equiv R₀ 1).hom.app X = (ρ.func R₀).map (𝟙 _) at h1
  have hg : g * g = 1 := by
    change Multiplicative.ofAdd (Multiplicative.toAdd g + Multiplicative.toAdd g) =
      Multiplicative.ofAdd 0
    generalize Multiplicative.toAdd g = a
    revert a; decide
  simp only [Category.id_comp, CategoryTheory.Functor.map_id] at hm h1
  erw [Category.comp_id] at hm
  refine hm.symm.trans ((congrArg (fun y => ((ρ.equiv R₀ y).hom.app X :
    (ρ.func R₀).obj X ⟶ (ρ.func R₀).obj X)) hg).trans ?_)
  exact h1

/-- `Rep(ℤ/2)` is a category; the identity of the unit object has identity components.
Catalogue: rt-def-rep-hom-g. -/
theorem rep_id_app :
    GroupPrestack.EquivariantFunctor.Hom.app (𝟙 trivialRep) R₀ = 𝟙 (𝟭 Bool) := rfl

/-- `Hom_G` composes: `x ↦ (1 2)((0 1) x)`, not `(0 1)((1 2) x)`.
Catalogue: rt-def-rep-hom-g. -/
theorem equivariantFunctor_comp_obj :
    ((GroupPrestack.EquivariantFunctor.comp (mulLeftEquivariant S3 (Equiv.swap 0 1))
      (mulLeftEquivariant S3 (Equiv.swap 1 2))).func R₀).obj ⟨1⟩ =
        ⟨Equiv.swap 1 2 * Equiv.swap 0 1⟩ ∧ Equiv.swap (1 : Fin 3) 2 * Equiv.swap 0 1 ≠
          Equiv.swap 0 1 * Equiv.swap 1 2 :=
  ⟨rfl, by decide⟩

/-- The identity of `Hom_G(C, C)` fixes `(0 1)`. Catalogue: rt-def-rep-hom-g. -/
theorem equivariantFunctor_id_obj :
    ((GroupPrestack.EquivariantFunctor.id translS3).func R₀).obj ⟨Equiv.swap 0 1⟩ =
      ⟨Equiv.swap 0 1⟩ := rfl

/-- Restriction along `𝟙` keeps left multiplication by `(0 1)`: `1 ↦ (0 1)`.
Catalogue: rt-def-l-mod-s-modules-arc-lie-algebra. -/
theorem equivariantFunctor_restrict_obj :
    ((GroupPrestack.EquivariantFunctor.restrict (𝟙 _) mulLeftS3).func R₀).obj ⟨1⟩ =
      ⟨Equiv.swap 0 1⟩ := by
  simp [GroupPrestack.EquivariantFunctor.restrict, mulLeftS3, mulLeftEquivariant, mulLeftPerm]

/-- A strongly equivariant `L : E' → E` with `L ⋙ oblv ≅ o` as weakly equivariant functors is
isomorphic to the lift of `o` as a strongly equivariant functor (by `fac` and `uniq`).
Catalogue: rt-def-l-mod-s-modules-arc-lie-algebra. -/
theorem arcLieModCat_lift_unique {B : Type} [CommRing B]
    {K : CommAlgCat.{0} B ⥤ GrpCat.{0}}
    {Q : CommAlgCat.{0} B ⥤ Cat.{0, 0}} (A : GroupPrestack.ArcLieModCat K Q)
    {E' : CommAlgCat.{0} B ⥤ Cat.{0, 0}} (s : GroupPrestack.StrongAction K E')
    (o : GroupPrestack.EquivariantFunctor (GroupPrestack.CategoryAction.restrict
      ((Functor.leftUnitor K).inv ≫ Functor.whiskerRight (CommAlgCat.toReduction B) K) s)
      (GroupPrestack.CategoryAction.trivial K Q))
    (L : GroupPrestack.EquivariantFunctor s A.strong)
    (θ : (L.restrict ((Functor.leftUnitor K).inv ≫
      Functor.whiskerRight (CommAlgCat.toReduction B) K)).comp A.oblv ≅ o) :
    Nonempty (L ≅ A.lift s o) :=
  ⟨A.uniq s L (A.lift s o) (θ ≪≫ (A.fac s o).symm)⟩

/-- Every strongly equivariant `L : E' → E` is, up to isomorphism of strongly equivariant
functors, the lift of `L ⋙ oblv`: `E` is determined by `oblv`.
Catalogue: rt-def-l-mod-s-modules-arc-lie-algebra. -/
theorem arcLieModCat_eq_lift {B : Type} [CommRing B]
    {K : CommAlgCat.{0} B ⥤ GrpCat.{0}}
    {Q : CommAlgCat.{0} B ⥤ Cat.{0, 0}} (A : GroupPrestack.ArcLieModCat K Q)
    {E' : CommAlgCat.{0} B ⥤ Cat.{0, 0}} (s : GroupPrestack.StrongAction K E')
    (L : GroupPrestack.EquivariantFunctor s A.strong) :
    Nonempty (L ≅ A.lift s ((L.restrict ((Functor.leftUnitor K).inv ≫
      Functor.whiskerRight (CommAlgCat.toReduction B) K)).comp A.oblv)) :=
  ⟨A.uniq s _ _ (A.fac s _).symm⟩

/-- `M(GR)` when `GR` is itself a stage (`true` terminal in `Bool`) is that stage: a limit would
give the first stage. Catalogue: rt-def-abstract-category-m-d-modules-affine-grassmannian. -/
theorem abstractDModules_of_terminal (M : Bool ⥤ Cat.{0, 0}) :
    Nonempty (AffineGrassmannian.abstractDModules M ≅ M.obj true) :=
  ⟨(colimit.isColimit M).coconePointUniqueUpToIso (colimitOfDiagramTerminal isTerminalTop M)⟩

/-- `ω` on `𝔸¹`: `X · ∂ = -(1 · X)' = -1`.
Catalogue: rt-def-d-modules-gr-sheaves-right-d-modules-via-continuous-action-d. -/
theorem omegaLine_X_act :
    omegaLine.act X ⟨Polynomial.mkDerivation ℚ 1,
      mem_continuousDerivations_of_bot_mem directedOn_univ_ideal (Set.mem_univ ⊥) _⟩ = -1 := by
  simp [omegaLine, omegaAct]

/-- Degenerate: with no closed subschemes (`𝓘 = ∅`) there is no continuous right action (`0` is
supported nowhere).
Catalogue: rt-def-d-modules-gr-sheaves-right-d-modules-via-continuous-action-d. -/
theorem continuousRightDerAction_empty :
    IsEmpty (IndAffine.ContinuousRightDerAction ℚ ℚ[X] ∅ directedOn_empty_ideal ℚ[X]) :=
  ⟨fun a => by obtain ⟨I, hI, -⟩ := a.supported 0; simp at hI⟩

/-- The monodromic subcategory generated by `false ∈ Bool` is `{false}`: colimits of copies of
`false` are `false`. Catalogue: rt-def-monodromic-subcategory-d-mod-mon. -/
theorem monodromic_pickFalse_eq {X : Bool} (hX : AffineGrassmannian.monodromic pickFalse X) :
    X = false := by
  have hle : ∀ b : Bool, b ≤ false → b = false := by decide
  induction hX with
  | of_mem X hX =>
    obtain ⟨_, ⟨e⟩⟩ := hX
    exact hle _ e.inv.down.down
  | of_isoClosure e _ ih =>
    subst ih
    exact hle _ e.inv.down.down
  | of_colimitPresentation pres _ ih =>
    exact hle _ (pres.isColimit.desc
      { pt := false
        ι := { app := fun j => eqToHom (ih j)
               naturality := fun _ _ _ => Subsingleton.elim _ _ } }).down.down

/-- The monodromic subcategory excludes something: `true` is not generated by `false`.
Catalogue: rt-def-monodromic-subcategory-d-mod-mon. -/
theorem not_monodromic_pickFalse_true : ¬ AffineGrassmannian.monodromic pickFalse true :=
  fun h => absurd (monodromic_pickFalse_eq h) (by decide)

section Etale

open GroupPrestack

variable {Γ : Type} [Group Γ] {Q : CommAlgCat.{0} ℚ ⥤ Cat.{v, w}}

/-- The map `K → K_dR ×_{S_dR} S`, `K(R) → K(R_red)`, for the constant `K = Γ`. -/
abbrev toDR (Γ : Type) [Group Γ] :
    constGrp Γ ⟶ CommAlgCat.nilradicalReduction ℚ ⋙ constGrp Γ :=
  (Functor.leftUnitor (constGrp Γ)).inv ≫
    Functor.whiskerRight (CommAlgCat.toReduction ℚ) (constGrp Γ)

/-- A strong action of a constant group acts on morphisms of `Discrete Γ` by `eqToHom`. -/
theorem act_map_eq {F : CommAlgCat.{0} ℚ ⥤ Cat.{v, w}} (s : StrongAction (constGrp Γ) F)
    (R : CommAlgCat.{0} ℚ) : ∀ {x y : Discrete Γ} (m : x ⟶ y),
    (s.act R).map m = eqToHom (congrArg _ (Discrete.ext (Discrete.eq_of_hom m))) := by
  rintro ⟨x⟩ ⟨y⟩ ⟨⟨⟨⟩⟩⟩; simp

/-- The weak action of a constant group has the unit of the strong one. -/
theorem restrict_ε {F : CommAlgCat.{0} ℚ ⥤ Cat.{v, w}} (s : StrongAction (constGrp Γ) F)
    (R : CommAlgCat.{0} ℚ) (X : F.obj R) :
    (Functor.LaxMonoidal.ε ((s.restrict (toDR Γ)).act R)).app X =
      (Functor.LaxMonoidal.ε (s.act R)).app X := by
  erw [Functor.LaxMonoidal.comp_ε]
  rw [NatTrans.comp_app]
  erw [act_map_eq s R]
  exact Category.comp_id _

/-- The weak action of a constant group has the multiplication of the strong one. -/
theorem restrict_μ {F : CommAlgCat.{0} ℚ ⥤ Cat.{v, w}} (s : StrongAction (constGrp Γ) F)
    (R : CommAlgCat.{0} ℚ) (g h : Γ) (X : F.obj R) :
    (Functor.LaxMonoidal.μ ((s.restrict (toDR Γ)).act R) ⟨g⟩ ⟨h⟩).app X =
      (Functor.LaxMonoidal.μ (s.act R) ⟨g⟩ ⟨h⟩).app X := by
  erw [Functor.LaxMonoidal.comp_μ]
  rw [NatTrans.comp_app]
  erw [act_map_eq s R]
  exact Category.comp_id _

/-- The weak action of a constant group has the base change of the strong one. -/
theorem restrict_baseChange {F : CommAlgCat.{0} ℚ ⥤ Cat.{v, w}}
    (s : StrongAction (constGrp Γ) F) {R R' : CommAlgCat.{0} ℚ} (f : R ⟶ R') (g : Γ)
    (X : F.obj R) :
    ((s.restrict (toDR Γ)).baseChange f g).hom.app X = (s.baseChange f g).hom.app X := by
  change (s.baseChange f g).hom.app X ≫ ((s.act R').map _).app _ = _
  erw [act_map_eq s R']
  exact Category.comp_id _

/-- The unit of the trivial action is the identity. -/
theorem trivial_ε {k : Type} [CommRing k] (G : CommAlgCat.{0} k ⥤ GrpCat.{0})
    (F : CommAlgCat.{0} k ⥤ Cat.{v, w}) (R : CommAlgCat.{0} k) (X : F.obj R) :
    (Functor.LaxMonoidal.ε ((CategoryAction.trivial G F).act R)).app X = 𝟙 X := rfl

/-- The multiplication of the trivial action is the identity. -/
theorem trivial_μ {k : Type} [CommRing k] (G : CommAlgCat.{0} k ⥤ GrpCat.{0})
    (F : CommAlgCat.{0} k ⥤ Cat.{v, w}) (R : CommAlgCat.{0} k) (g h : G.obj R) (X : F.obj R) :
    (Functor.LaxMonoidal.μ ((CategoryAction.trivial G F).act R) ⟨g⟩ ⟨h⟩).app X = 𝟙 X := rfl

/-- The base change of the trivial action is the identity. -/
theorem trivial_baseChange {k : Type} [CommRing k] (G : CommAlgCat.{0} k ⥤ GrpCat.{0})
    (F : CommAlgCat.{0} k ⥤ Cat.{v, w}) {R R' : CommAlgCat.{0} k} (f : R ⟶ R') (g : G.obj R)
    (X : F.obj R) :
    ((CategoryAction.trivial G F).baseChange f g).hom.app X = 𝟙 _ := by
  simp [CategoryAction.trivial]

/-- An isomorphism in `Hom_G(C, D)` from componentwise isomorphisms whose forward maps
commute with the equivariance and the base-change isomorphisms. -/
def equivIsoMk {k : Type} [CommRing k] {G : CommAlgCat.{0} k ⥤ GrpCat.{0}}
    {F F' : CommAlgCat.{0} k ⥤ Cat.{v, w}}
    {a : CategoryAction G F} {b : CategoryAction G F'} {Φ Ψ : EquivariantFunctor a b}
    (e : ∀ R, Φ.func R ≅ Ψ.func R)
    (h₁ : ∀ R g X, ((b.act R).obj ⟨g⟩).map ((e R).hom.app X) ≫ (Ψ.equiv R g).hom.app X =
      (Φ.equiv R g).hom.app X ≫ (e R).hom.app (((a.act R).obj ⟨g⟩).obj X))
    (h₂ : ∀ {R R'} (f : R ⟶ R') X,
      (F'.map f).toFunctor.map ((e R).hom.app X) ≫ (Ψ.baseChange f).hom.app X =
        (Φ.baseChange f).hom.app X ≫ (e R').hom.app ((F.map f).toFunctor.obj X)) :
    Φ ≅ Ψ where
  hom := ⟨fun R => (e R).hom, h₁, h₂⟩
  inv :=
    { app := fun R => (e R).inv
      app_equiv := fun R g X => by
        rw [← cancel_epi (((b.act R).obj ⟨g⟩).map ((e R).hom.app X)), ← Functor.map_comp_assoc,
          Iso.hom_inv_id_app, CategoryTheory.Functor.map_id, Category.id_comp,
          reassoc_of% (h₁ R g X), Iso.hom_inv_id_app, Category.comp_id]
      app_baseChange := fun f X => by
        rw [← cancel_epi ((F'.map f).toFunctor.map ((e _).hom.app X)), ← Functor.map_comp_assoc,
          Iso.hom_inv_id_app, CategoryTheory.Functor.map_id, Category.id_comp,
          reassoc_of% (h₂ f X), Iso.hom_inv_id_app, Category.comp_id] }
  hom_inv_id := EquivariantFunctor.Hom.ext (funext fun R => (e R).hom_inv_id)
  inv_hom_id := EquivariantFunctor.Hom.ext (funext fun R => (e R).inv_hom_id)

/-- The componentwise isomorphisms `Φ_R ≅ Ψ_R` of an isomorphism `Φ ≅ Ψ` in `Hom_G`. -/
def appIso {k : Type} [CommRing k] {G : CommAlgCat.{0} k ⥤ GrpCat.{0}}
    {F F' : CommAlgCat.{0} k ⥤ Cat.{v, w}}
    {a : CategoryAction G F} {b : CategoryAction G F'} {Φ Ψ : EquivariantFunctor a b}
    (θ : Φ ≅ Ψ) (R : CommAlgCat.{0} k) : Φ.func R ≅ Ψ.func R where
  hom := θ.hom.app R
  inv := θ.inv.app R
  hom_inv_id := congrArg (EquivariantFunctor.Hom.app · R) θ.hom_inv_id
  inv_hom_id := congrArg (EquivariantFunctor.Hom.app · R) θ.inv_hom_id

variable (Γ Q) in
/-- `oblv = id : Q → Q`, from the weak action underlying the trivial strong one to the
trivial action. -/
def oblvId : EquivariantFunctor ((CategoryAction.trivial
    (CommAlgCat.nilradicalReduction ℚ ⋙ constGrp Γ) Q).restrict (toDR Γ))
    (CategoryAction.trivial (constGrp Γ) Q) where
  func _ := 𝟭 _
  baseChange _ := Iso.refl _
  baseChange_id _ _ := by simp
  baseChange_comp _ _ _ := by simp
  equiv _ _ := Iso.refl _
  equiv_one R X := by
    rw [restrict_ε, trivial_ε, trivial_ε]
    dsimp [CategoryAction.trivial, CategoryAction.restrict]
    simp
  equiv_mul R g h X := by
    rw [restrict_μ, trivial_μ, trivial_μ]
    dsimp [CategoryAction.trivial, CategoryAction.restrict]
    simp
  equiv_baseChange f g X := by
    rw [restrict_baseChange, trivial_baseChange, trivial_baseChange]
    dsimp [CategoryAction.trivial, CategoryAction.restrict]
    simp

variable (Q) in
/-- The strongly equivariant lift of a weakly equivariant `o : E' → Q`: `o` itself, the
strong and the weak actions of the étale group `Γ` having the same group elements. -/
def liftId {E : CommAlgCat.{0} ℚ ⥤ Cat.{v, w}} (s : StrongAction (constGrp Γ) E)
    (o : EquivariantFunctor (s.restrict (toDR Γ)) (CategoryAction.trivial (constGrp Γ) Q)) :
    EquivariantFunctor s
      (CategoryAction.trivial (CommAlgCat.nilradicalReduction ℚ ⋙ constGrp Γ) Q) where
  func := o.func
  baseChange := o.baseChange
  baseChange_id := o.baseChange_id
  baseChange_comp := o.baseChange_comp
  equiv R g := o.equiv R g
  equiv_one R X := by
    have h := o.equiv_one R X
    rw [restrict_ε, trivial_ε] at h
    rw [trivial_ε]
    exact h
  equiv_mul R g h X := by
    have e := o.equiv_mul R g h X
    rw [restrict_μ, trivial_μ] at e
    rw [trivial_μ]
    exact e
  equiv_baseChange f g X := by
    have e := o.equiv_baseChange f g X
    rw [restrict_baseChange, trivial_baseChange] at e
    rw [trivial_baseChange]
    exact e

/-- `lift ⋙ oblv ≅ o` as weakly equivariant functors. -/
def facIso {E : CommAlgCat.{0} ℚ ⥤ Cat.{v, w}} (s : StrongAction (constGrp Γ) E)
    (o : EquivariantFunctor (s.restrict (toDR Γ)) (CategoryAction.trivial (constGrp Γ) Q)) :
    ((liftId Q s o).restrict (toDR Γ)).comp (oblvId Γ Q) ≅ o :=
  equivIsoMk (fun R => Functor.rightUnitor (o.func R))
    (fun R g X => by
      dsimp [EquivariantFunctor.comp, EquivariantFunctor.restrict, oblvId, liftId,
        CategoryAction.trivial]
      simp only [Category.id_comp, Category.comp_id]
      erw [Category.id_comp]
      rfl)
    (fun f X => by
      dsimp [EquivariantFunctor.comp, EquivariantFunctor.restrict, oblvId, liftId,
        CategoryAction.trivial]
      simp)

/-- The equivariance of `L ⋙ oblv` is that of `L`. -/
theorem comp_oblv_equiv {E : CommAlgCat.{0} ℚ ⥤ Cat.{v, w}} {s : StrongAction (constGrp Γ) E}
    (L : EquivariantFunctor s
      (CategoryAction.trivial (CommAlgCat.nilradicalReduction ℚ ⋙ constGrp Γ) Q))
    (R : CommAlgCat.{0} ℚ) (g : Γ) (X : E.obj R) :
    (((L.restrict (toDR Γ)).comp (oblvId Γ Q)).equiv R g).hom.app X =
      (L.equiv R g).hom.app X := by
  show 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _ ≫ (L.equiv R g).hom.app X ≫ 𝟙 _ = _
  simp only [Category.id_comp, Category.comp_id]

/-- The base change of `L ⋙ oblv` is that of `L`. -/
theorem comp_oblv_baseChange {E : CommAlgCat.{0} ℚ ⥤ Cat.{v, w}}
    {s : StrongAction (constGrp Γ) E}
    (L : EquivariantFunctor s
      (CategoryAction.trivial (CommAlgCat.nilradicalReduction ℚ ⋙ constGrp Γ) Q))
    {R R' : CommAlgCat.{0} ℚ} (f : R ⟶ R') (X : E.obj R) :
    (((L.restrict (toDR Γ)).comp (oblvId Γ Q)).baseChange f).hom.app X =
      (L.baseChange f).hom.app X := by
  show 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _ ≫ (L.baseChange f).hom.app X ≫ 𝟙 _ = _
  simp only [Category.id_comp, Category.comp_id]

/-- Two strongly equivariant `L₁, L₂ : E' → Q` with `L₁ ⋙ oblv ≅ L₂ ⋙ oblv` as weakly
equivariant functors are isomorphic as strongly equivariant functors. -/
def uniqIso {E : CommAlgCat.{0} ℚ ⥤ Cat.{v, w}} (s : StrongAction (constGrp Γ) E)
    (L₁ L₂ : EquivariantFunctor s
      (CategoryAction.trivial (CommAlgCat.nilradicalReduction ℚ ⋙ constGrp Γ) Q))
    (θ : (L₁.restrict (toDR Γ)).comp (oblvId Γ Q) ≅ (L₂.restrict (toDR Γ)).comp (oblvId Γ Q)) :
    L₁ ≅ L₂ :=
  equivIsoMk (fun R => (Functor.rightUnitor (L₁.func R)).symm ≪≫ appIso θ R ≪≫
      Functor.rightUnitor (L₂.func R))
    (fun R g X => by
      have e := θ.hom.app_equiv R g X
      rw [comp_oblv_equiv, comp_oblv_equiv] at e
      change (θ.hom.app R).app X ≫ (L₂.equiv R g).hom.app X =
        (L₁.equiv R g).hom.app X ≫ (θ.hom.app R).app _ at e
      show (𝟙 _ ≫ (θ.hom.app R).app X ≫ 𝟙 _) ≫ (L₂.equiv R g).hom.app X =
        (L₁.equiv R g).hom.app X ≫ (𝟙 _ ≫ (θ.hom.app R).app _ ≫ 𝟙 _)
      simp only [Category.id_comp, Category.comp_id]
      exact e.trans (congrArg _ (Category.comp_id _).symm))
    (fun f X => by
      have e := θ.hom.app_baseChange f X
      rw [comp_oblv_baseChange, comp_oblv_baseChange] at e
      show (Q.map f).toFunctor.map (𝟙 _ ≫ (θ.hom.app _).app X ≫ 𝟙 _) ≫
          (L₂.baseChange f).hom.app X =
        (L₁.baseChange f).hom.app X ≫ (𝟙 _ ≫ (θ.hom.app _).app _ ≫ 𝟙 _)
      simp only [Category.id_comp, Category.comp_id]
      exact e.trans (congrArg _ (Category.comp_id _).symm))

variable (Γ Q) in
def etaleArcLieModCat : ArcLieModCat (constGrp Γ) Q where
  E := Q
  strong := CategoryAction.trivial _ Q
  oblv := oblvId Γ Q
  lift s o := liftId Q s o
  fac s o := facIso s o
  uniq s L₁ L₂ θ := uniqIso s L₁ L₂ θ

end Etale

/-- `Vect = ModuleCat ℚ`, as the constant family of categories over `Spec ℚ`. -/
abbrev vectFamily : CommAlgCat.{0} ℚ ⥤ Cat.{0, 1} :=
  (Functor.const _).obj (Cat.of (ModuleCat.{0} ℚ))

/-- Degenerate: `L⁺(𝔤)-mod_S` over `S = Spec ℚ` for the finite étale group `S₃` (`𝔤 = 0`), with
`QCoh(S) = Vect`: `E = Vect`, the trivial strong action, `oblv = id`, `lift = o`, every structure
map an identity. Catalogue: rt-def-l-mod-s-modules-arc-lie-algebra. -/
def s3ArcLieModVect : GroupPrestack.ArcLieModCat (constGrp S3) vectFamily :=
  etaleArcLieModCat S3 vectFamily

section HomG

open GroupPrestack

variable {k : Type} [CommRing k] {G : CommAlgCat.{0} k ⥤ GrpCat.{0}}
  {F₁ F₂ F₃ F₄ : CommAlgCat.{0} k ⥤ Cat.{v, w}} {a₁ : CategoryAction G F₁}
  {a₂ : CategoryAction G F₂} {a₃ : CategoryAction G F₃} {a₄ : CategoryAction G F₄}

/-- Composition in `Hom_G` is associative up to isomorphism. -/
def compAssoc (Φ : EquivariantFunctor a₁ a₂) (Ψ : EquivariantFunctor a₂ a₃)
    (Ξ : EquivariantFunctor a₃ a₄) : (Φ.comp Ψ).comp Ξ ≅ Φ.comp (Ψ.comp Ξ) :=
  equivIsoMk (fun R => Functor.associator (Φ.func R) (Ψ.func R) (Ξ.func R))
    (fun R g X => by simp [EquivariantFunctor.comp])
    (fun f X => by simp [EquivariantFunctor.comp])

/-- Composition in `Hom_G` is functorial in its second argument. -/
def compWhisker (Φ : EquivariantFunctor a₁ a₂) {Ψ Ψ' : EquivariantFunctor a₂ a₃}
    (θ : Ψ ≅ Ψ') : Φ.comp Ψ ≅ Φ.comp Ψ' :=
  equivIsoMk (fun R => Functor.isoWhiskerLeft (Φ.func R) (appIso θ R))
    (fun R g X => by
      have h₁ := θ.hom.app_equiv R g ((Φ.func R).obj X)
      have h₂ := (θ.hom.app R).naturality ((Φ.equiv R g).hom.app X)
      simp only [EquivariantFunctor.comp, appIso, Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app,
        Functor.associator_hom_app, Functor.associator_inv_app, Functor.isoWhiskerLeft_hom,
        Functor.isoWhiskerRight_hom, Functor.whiskerLeft_app, Functor.whiskerRight_app,
        Functor.comp_obj, Category.id_comp, Category.comp_id] at h₁ h₂ ⊢
      rw [reassoc_of% h₁, Category.assoc, h₂])
    (fun f X => by
      have h₁ := θ.hom.app_baseChange f ((Φ.func _).obj X)
      have h₂ := (θ.hom.app _).naturality ((Φ.baseChange f).hom.app X)
      simp only [EquivariantFunctor.comp, appIso, Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app,
        Functor.associator_hom_app, Functor.associator_inv_app, Functor.isoWhiskerLeft_hom,
        Functor.isoWhiskerRight_hom, Functor.whiskerLeft_app, Functor.whiskerRight_app,
        Functor.comp_obj, Category.id_comp, Category.comp_id] at h₁ h₂ ⊢
      rw [reassoc_of% h₁, Category.assoc, h₂])

/-- The identity is a left unit for composition in `Hom_G`, after restriction. -/
def idComp {G' : CommAlgCat.{0} k ⥤ GrpCat.{0}} (φ : G' ⟶ G) {b : CategoryAction G' F₂}
    (Φ : EquivariantFunctor (a₁.restrict φ) b) :
    ((EquivariantFunctor.id a₁).restrict φ).comp Φ ≅ Φ :=
  equivIsoMk (fun R => Functor.leftUnitor (Φ.func R))
    (fun R g X => by
      simp [EquivariantFunctor.comp, EquivariantFunctor.id, EquivariantFunctor.restrict]
      show _ = _ ≫ (Φ.func R).map (𝟙 _ ≫ 𝟙 _)
      rw [Category.comp_id, CategoryTheory.Functor.map_id, Category.comp_id])
    (fun f X => by simp [EquivariantFunctor.comp, EquivariantFunctor.id,
      EquivariantFunctor.restrict])

end HomG

/-- `L⁺(𝔤)-mod_S` is unique: any two `ArcLieModCat K Q` have equivalent categories `E(R)`, by
`lift` both ways, `fac` to compare the composites with `oblv`, and `uniq` to identify them with
the identity. Catalogue: rt-def-l-mod-s-modules-arc-lie-algebra. -/
theorem arcLieModCat_equivalent {B : Type} [CommRing B] {K : CommAlgCat.{0} B ⥤ GrpCat.{0}}
    {Q : CommAlgCat.{0} B ⥤ Cat.{v, w}} (A₁ A₂ : GroupPrestack.ArcLieModCat K Q)
    (R : CommAlgCat.{0} B) :
    Nonempty (A₁.E.obj R ≌ A₂.E.obj R) := by
  let φ : K ⟶ CommAlgCat.nilradicalReduction B ⋙ K :=
    (Functor.leftUnitor K).inv ≫ Functor.whiskerRight (CommAlgCat.toReduction B) K
  let L := A₂.lift A₁.strong A₁.oblv
  let M := A₁.lift A₂.strong A₂.oblv
  have e₁ : L.comp M ≅ GroupPrestack.EquivariantFunctor.id A₁.strong :=
    A₁.uniq A₁.strong _ _ (compAssoc (L.restrict φ) (M.restrict φ) A₁.oblv ≪≫
      compWhisker (L.restrict φ) (A₁.fac A₂.strong A₂.oblv) ≪≫ A₂.fac A₁.strong A₁.oblv ≪≫
        (idComp φ A₁.oblv).symm)
  have e₂ : M.comp L ≅ GroupPrestack.EquivariantFunctor.id A₂.strong :=
    A₂.uniq A₂.strong _ _ (compAssoc (M.restrict φ) (L.restrict φ) A₂.oblv ≪≫
      compWhisker (M.restrict φ) (A₂.fac A₁.strong A₁.oblv) ≪≫ A₁.fac A₂.strong A₂.oblv ≪≫
        (idComp φ A₂.oblv).symm)
  exact ⟨CategoryTheory.Equivalence.mk (L.func R) (M.func R) (appIso e₁ R).symm (appIso e₂ R)⟩

/-- For the trivial group `K = 1`, `L⁺(𝔤)-mod_S = QCoh(S)`: an `ArcLieModCat` with `E = Q` exists
(the étale model), and every `ArcLieModCat 1 Q` has `E(R) ≃ Q(R)`.
Catalogue: rt-def-l-mod-s-modules-arc-lie-algebra. -/
theorem arcLieModCat_trivial (Q : CommAlgCat.{0} ℚ ⥤ Cat.{0, 0}) :
    (∃ A : GroupPrestack.ArcLieModCat (constGrp (Multiplicative (ZMod 1))) Q, A.E = Q) ∧
      ∀ (A : GroupPrestack.ArcLieModCat (constGrp (Multiplicative (ZMod 1))) Q)
        (R : CommAlgCat.{0} ℚ), Nonempty (A.E.obj R ≌ Q.obj R) :=
  ⟨⟨etaleArcLieModCat _ Q, rfl⟩, fun A R => arcLieModCat_equivalent A (etaleArcLieModCat _ Q) R⟩

/-- `θ_g` is natural in `R`: in `Rep(ℤ/3)` on `SingleObj (ℤ/3)`, `θ_g` at `R₀` and at `R'` commute
with `ρ`'s base change along `f : R₀ → R'` (by `equiv_baseChange`; `θ_g` may be a generator
here, unlike for `ℤ/2`, where `rep_theta_sq` forces `θ_g = 1`). Catalogue: rt-def-rep-hom-g. -/
theorem rep_theta_natural (ρ : GroupPrestack.Rep (constGrp (Multiplicative (ZMod 3))) cyc3)
    {R' : CommAlgCat.{0} ℚ} (f : R₀ ⟶ R') (g : Multiplicative (ZMod 3)) (X : cyc3.obj R₀) :
    (cyc3.map f).toFunctor.map ((ρ.equiv R₀ g).hom.app X) ≫ (ρ.baseChange f).hom.app X =
      (ρ.baseChange f).hom.app X ≫ (ρ.equiv R' g).hom.app ((cyc3.map f).toFunctor.obj X) := by
  have h := ρ.equiv_baseChange f g X
  rw [trivial_baseChange, trivial_baseChange] at h
  erw [CategoryTheory.Functor.map_id, Category.comp_id, Category.id_comp] at h
  exact h

/-- Degenerate: an action of the trivial group prestack acts by functors isomorphic to the
identity. Catalogue: rt-def-g-mod-categories-acted-group-prestack-g. -/
theorem categoryAction_trivialGroup {F : CommAlgCat.{0} ℚ ⥤ Cat.{0, 0}}
    (a : GroupPrestack.CategoryAction (constGrp (Multiplicative (ZMod 1))) F)
    (R : CommAlgCat.{0} ℚ) (g : Multiplicative (ZMod 1)) :
    Nonempty ((a.act R).obj ⟨g⟩ ≅ 𝟭 _) := by
  obtain rfl : g = 1 := Subsingleton.elim _ _
  exact ⟨(Functor.Monoidal.εIso (a.act R)).symm⟩

/-- The base-change coherences exclude something: no action of `ℤ/2` on `SingleObj (ℤ/3)` (in
particular not the trivial one) has base change along `𝟙 R₀` a generator of `ℤ/3`.
Catalogue: rt-def-g-mod-categories-acted-group-prestack-g. -/
theorem cyc3_baseChange_generator_not_categoryAction :
    ¬ ∃ a : GroupPrestack.CategoryAction (constGrp (Multiplicative (ZMod 2))) cyc3,
      ∀ g X, (a.baseChange (𝟙 R₀) g).hom.app X =
        (Multiplicative.ofAdd 1 : Multiplicative (ZMod 3)) := by
  rintro ⟨a, ha⟩
  have h := a.baseChange_id R₀ 1 (SingleObj.star (Multiplicative (ZMod 3)))
  have h3 : (Multiplicative.ofAdd 1 : Multiplicative (ZMod 3)) = 1 :=
    (ha 1 (SingleObj.star _)).symm.trans (h.trans (eqToHom_refl _ _))
  exact absurd h3 (by decide)

/-- Degenerate: a strong action of the trivial group prestack acts by functors isomorphic to the
identity. Catalogue: rt-def-strong-action-group-scheme-category. -/
theorem strongAction_trivialGroup {F : CommAlgCat.{0} ℚ ⥤ Cat.{0, 0}}
    (s : GroupPrestack.StrongAction (constGrp (Multiplicative (ZMod 1))) F)
    (R : CommAlgCat.{0} ℚ) (g : Multiplicative (ZMod 1)) :
    Nonempty ((s.act R).obj ⟨g⟩ ≅ 𝟭 _) := by
  obtain rfl : g = 1 := Subsingleton.elim _ _
  exact ⟨(Functor.Monoidal.εIso (s.act R)).symm⟩

/-- The additive group `𝔾_a`, `R ↦ (R, +)`. -/
def Ga : CommAlgCat.{0} ℚ ⥤ GrpCat.{0} where
  obj R := GrpCat.of (Multiplicative R)
  map f := GrpCat.ofHom (AddMonoidHom.toMultiplicative f.hom.toRingHom.toAddMonoidHom)
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The points of `𝔸¹`, `R ↦ Discrete R`. -/
abbrev pointsA1 : CommAlgCat.{0} ℚ ⥤ Cat.{0, 0} := forget (CommAlgCat.{0} ℚ) ⋙ typeToCat

/-- Translation `x ↦ x + a` on `Discrete R`. -/
def gaTranslFun (R : CommAlgCat.{0} ℚ) :
    Discrete (Multiplicative R) ⥤ (Discrete R ⥤ Discrete R) :=
  Discrete.functor fun g => Discrete.functor fun x => ⟨x + Multiplicative.toAdd g⟩

/-- Translation is monoidal. -/
def gaTranslCore (R : CommAlgCat.{0} ℚ) : (gaTranslFun R).CoreMonoidal where
  εIso := Discrete.natIso fun x => Discrete.eqToIso (add_zero x.as).symm
  μIso g h := Discrete.natIso fun x =>
    Discrete.eqToIso (add_assoc x.as (Multiplicative.toAdd g.as) (Multiplicative.toAdd h.as))
  μIso_hom_natural_left _ _ := NatTrans.ext (funext fun _ => Subsingleton.elim _ _)
  μIso_hom_natural_right _ _ := NatTrans.ext (funext fun _ => Subsingleton.elim _ _)
  associativity _ _ _ := NatTrans.ext (funext fun _ => Subsingleton.elim _ _)
  left_unitality _ := NatTrans.ext (funext fun _ => Subsingleton.elim _ _)
  right_unitality _ := NatTrans.ext (funext fun _ => Subsingleton.elim _ _)

/-- `𝔾_a` acting (weakly) on the points of `𝔸¹` by translation. -/
def gaTransl : GroupPrestack.CategoryAction Ga pointsA1 where
  act R := gaTranslFun R
  monoidal R := (gaTranslCore R).toMonoidal
  baseChange {R _} f g := Discrete.natIso fun (x : Discrete R) =>
    Discrete.eqToIso (map_add f.hom x.as (Multiplicative.toAdd (g : Multiplicative R)))
  baseChange_id _ _ _ := @Subsingleton.elim _ (Discrete.instSubsingletonDiscreteHom _ _) _ _
  baseChange_comp _ _ _ _ := @Subsingleton.elim _ (Discrete.instSubsingletonDiscreteHom _ _) _ _
  baseChange_ε _ _ := @Subsingleton.elim _ (Discrete.instSubsingletonDiscreteHom _ _) _ _
  baseChange_μ _ _ _ _ := @Subsingleton.elim _ (Discrete.instSubsingletonDiscreteHom _ _) _ _

/-- Translation by `𝔾_a` on `𝔸¹` is a weak action that comes from no strong one: over `ℚ[ε]`,
`ε ∈ 𝔾_a(ℚ[ε])` dies in `𝔾_a(ℚ[ε]_red) = ℚ` but moves `0` to `ε`. Fails for
`StrongAction K F := CategoryAction K F`. Catalogue: rt-def-strong-action-group-scheme-category. -/
theorem gaTransl_not_strong :
    ¬ ∃ s : GroupPrestack.StrongAction Ga pointsA1, ∀ R g x,
      (((GroupPrestack.CategoryAction.restrict ((Functor.leftUnitor Ga).inv ≫
        Functor.whiskerRight (CommAlgCat.toReduction ℚ) Ga) s).act R).obj ⟨g⟩).obj x =
          ((gaTransl.act R).obj ⟨g⟩).obj x := by
  rintro ⟨s, hs⟩
  obtain ⟨e⟩ := strongAction_kernel_acts_trivially s (CommAlgCat.of ℚ (DualNumber ℚ))
    (Multiplicative.ofAdd DualNumber.eps) (by
      show Multiplicative.ofAdd (((CommAlgCat.toReduction ℚ).app
        (CommAlgCat.of ℚ (DualNumber ℚ))).hom DualNumber.eps) = Multiplicative.ofAdd 0
      rw [toReduction_eps])
  have h := Discrete.eq_of_hom (e.hom.app (⟨0⟩ : Discrete (DualNumber ℚ)))
  erw [hs] at h
  change (0 : DualNumber ℚ) + DualNumber.eps = 0 at h
  rw [zero_add] at h
  have h2 : (1 : ℚ) = 0 := congrArg TrivSqZeroExt.snd h
  exact one_ne_zero h2

/-- `ℤ/3`, written multiplicatively. -/
abbrev Z3 : Type := Multiplicative (ZMod 3)

/-- The automorphism `x` of the object of `SingleObj Z3`. -/
def z3Iso (x : Z3) (a b : SingleObj Z3) : a ≅ b where
  hom := x
  inv := (x⁻¹ : Z3)
  hom_inv_id := inv_mul_cancel x
  inv_hom_id := mul_inv_cancel x

/-- The unit of `Rep(1)` on `cyc3`: `𝟭`, trivial equivariance, identity base change.
Catalogue: rt-def-rep-hom-g. -/
def unitRep : GroupPrestack.Rep (constGrp (Multiplicative (ZMod 1))) cyc3 where
  func _ := 𝟭 _
  baseChange _ := Iso.refl _
  baseChange_id _ _ := rfl
  baseChange_comp _ _ _ := rfl
  equiv _ _ := Iso.refl _
  equiv_one _ _ := rfl
  equiv_mul _ _ _ _ := rfl
  equiv_baseChange _ _ _ := by
    simp only [GroupPrestack.CategoryAction.trivial, Iso.refl_hom, NatTrans.id_app,
      Functor.id_map, Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app, Functor.leftUnitor_hom_app,
      Functor.rightUnitor_inv_app, Functor.const_obj_obj, Functor.const_obj_map, Functor.comp_obj,
      Functor.id_obj, CategoryTheory.Functor.map_id, Category.comp_id]

/-- The base-change coherence of `Hom_G` excludes something: no object of `Rep(1)` on `cyc3` has
base change along `𝟙 R₀` a generator of `ℤ/3` (the source's `Φ_R = id ⊗ Φ` has identity base change
along `𝟙 R`). Fails for `EquivariantFunctor` without `baseChange_id`.
Catalogue: rt-def-rep-hom-g. -/
theorem rep1_cyc3_baseChange_id_not_generator :
    ¬ ∃ ρ : GroupPrestack.Rep (constGrp (Multiplicative (ZMod 1))) cyc3,
      ∀ X, (ρ.baseChange (𝟙 R₀)).hom.app X = (Multiplicative.ofAdd 1 : Z3) := by
  rintro ⟨ρ, hρ⟩
  have h := ρ.baseChange_id R₀ (SingleObj.star Z3)
  have h3 : (Multiplicative.ofAdd 1 : Z3) = 1 :=
    (hρ (SingleObj.star Z3)).symm.trans (h.trans (eqToHom_singleObj (M := Z3) _))
  exact absurd h3 (by decide)

/-- The structure map `ℚ → R`. -/
def fromR₀ (R : CommAlgCat.{0} ℚ) : R₀ ⟶ R := CommAlgCat.ofHom (Algebra.ofId ℚ R)

/-- `R₀ = ℚ` is initial among `ℚ`-algebras. -/
theorem fromR₀_unique {R : CommAlgCat.{0} ℚ} (f : R₀ ⟶ R) : f = fromR₀ R :=
  CommAlgCat.hom_ext (Subsingleton.elim _ _)

/-- A morphism of `SingleObj Z3` as an element of `Z3`. -/
abbrev el {a b : SingleObj Z3} (m : a ⟶ b) : Z3 := m

/-- `Rep(1) = Hom(Vect, Vect)` on `cyc3`: every object of `Rep(1)` with underlying functor `𝟭` is
isomorphic to the unit (its equivariance is trivial by `equiv_one`; its base change is a
coboundary, trivialised at the initial algebra `ℚ`, by `baseChange_comp`). Fails for
`EquivariantFunctor` without `baseChange_comp` (base change the generator along every `f`).
Catalogue: rt-def-rep-hom-g. -/
theorem rep1_cyc3_iso_unit (ρ : GroupPrestack.Rep (constGrp (Multiplicative (ZMod 1))) cyc3)
    (hρ : ∀ R, ρ.func R = 𝟭 _) : Nonempty (ρ ≅ unitRep) := by
  have hE : ∀ {a b : SingleObj Z3} (p : a = b), el (eqToHom p) = 1 := by
    rintro _ _ rfl; rfl
  let b : ∀ {R R' : CommAlgCat.{0} ℚ} (_ : R ⟶ R'), Z3 := fun f =>
    el ((ρ.baseChange f).hom.app (SingleObj.star Z3))
  let c : CommAlgCat.{0} ℚ → Z3 := fun R => b (fromR₀ R)
  have hmap : ∀ R (m : SingleObj.star Z3 ⟶ SingleObj.star Z3),
      el ((ρ.func R).map m) = el m := by
    intro R m
    rw [Functor.congr_hom (hρ R) m]
    change el (eqToHom _) * el m * el (eqToHom _) = el m
    erw [hE]
    rw [mul_one, one_mul]
  have hb : ∀ {R R' : CommAlgCat.{0} ℚ} (f : R ⟶ R'), c R' = b f * c R := by
    intro R R' f
    have h := ρ.baseChange_comp (fromR₀ R) f (SingleObj.star Z3)
    rw [fromR₀_unique (fromR₀ R ≫ f)] at h
    change c R' = el (eqToHom _) * b f * c R * el (eqToHom _) at h
    erw [hE] at h
    rw [mul_one, one_mul] at h
    exact h
  have ht : ∀ R g X, el ((ρ.equiv R g).hom.app X) = 1 := by
    intro R g X
    obtain rfl : g = 1 := Subsingleton.elim (α := Multiplicative (ZMod 1)) _ _
    have h := ρ.equiv_one R X
    change el ((ρ.equiv R 1).hom.app X) * 1 = el ((ρ.func R).map (𝟙 X)) at h
    rw [CategoryTheory.Functor.map_id, mul_one] at h
    exact h
  let e : ∀ R, ρ.func R ≅ unitRep.func R := fun R =>
    NatIso.ofComponents (fun X => z3Iso (c R)⁻¹ _ _) (fun {X Y} m => by
      obtain ⟨⟩ := X; obtain ⟨⟩ := Y
      change (c R)⁻¹ * el ((ρ.func R).map m) = el m * (c R)⁻¹
      erw [hmap, mul_comm])
  refine ⟨equivIsoMk e (fun R g X => ?_) (fun {R R'} f X => ?_)⟩
  · change 1 * (c R)⁻¹ = (c R)⁻¹ * el ((ρ.equiv R g).hom.app X)
    erw [ht, one_mul, mul_one]
  · obtain ⟨⟩ := X
    change 1 * (c R)⁻¹ = (c R')⁻¹ * b f
    rw [hb f, one_mul, mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one]

/-- The stage `Y = {0} ⊂ 𝔸¹`, `𝓘 = {(X)}`. -/
abbrev idealX : Set (Ideal ℚ[X]) := {Ideal.span {(X : ℚ[X])}}

/-- Continuity of vector fields on `𝔸¹` presented by the single stage `Y = {0}` (`𝓘 = {(X)}`):
`X ∂` is continuous, `∂` is not (`∂(X) = 1 ∉ (X)`). Fails for `continuousDerivations := ⊤` (all
derivations). Catalogue: rt-def-d-modules-gr-sheaves-right-d-modules-via-continuous-action-d. -/
theorem continuousDerivations_spanX :
    Polynomial.mkDerivation ℚ (X : ℚ[X]) ∈ IndAffine.continuousDerivations ℚ idealX
        (directedOn_singleton_ideal _) ∧
      Polynomial.mkDerivation ℚ (1 : ℚ[X]) ∉ IndAffine.continuousDerivations ℚ idealX
        (directedOn_singleton_ideal _) := by
  refine ⟨fun I hI => ⟨Ideal.span {X}, rfl, fun f _ => ?_⟩, fun h => ?_⟩
  · rw [Set.mem_singleton_iff.mp hI, derivation_apply_eq, Polynomial.mkDerivation_X]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span rfl)
  · obtain ⟨J, hJ, hJ'⟩ := h _ rfl
    have h1 := hJ' X (by rw [Set.mem_singleton_iff.mp hJ]; exact Ideal.subset_span rfl)
    rw [Polynomial.mkDerivation_X, Ideal.mem_span_singleton] at h1
    have h2 := Polynomial.X_dvd_iff.mp h1
    simp at h2

section GaBool

open GroupPrestack

/-- The constant family `Bool` (the order category `false ≤ true`). -/
abbrev boolFamily : CommAlgCat.{0} ℚ ⥤ Cat.{0, 0} := constCat Bool

/-- The map `𝔾_a → (𝔾_a)_dR ×_{S_dR} S`, `𝔾_a(R) → 𝔾_a(R_red)`. -/
abbrev gaToDR : Ga ⟶ CommAlgCat.nilradicalReduction ℚ ⋙ Ga :=
  (Functor.leftUnitor Ga).inv ≫ Functor.whiskerRight (CommAlgCat.toReduction ℚ) Ga

/-- Every `ḡ ∈ 𝔾_a(R_red)` lifts to `𝔾_a(R)` (`R → R_red` is onto). -/
theorem gaToDR_surjective (R : CommAlgCat.{0} ℚ)
    (g : (CommAlgCat.nilradicalReduction ℚ ⋙ Ga).obj R) :
    ∃ g' : Ga.obj R, (gaToDR.app R).hom g' = g := by
  obtain ⟨x, hx⟩ := Ideal.Quotient.mk_surjective (Multiplicative.toAdd g)
  exact ⟨Multiplicative.ofAdd x, congrArg Multiplicative.ofAdd hx⟩

/-- Under a weakly equivariant `o : E → Bool`, `o(X · ḡ) = o(X)` for every
`ḡ ∈ 𝔾_a(R_red)` (through any lift `g` of `ḡ`, by `θ_g`). -/
theorem gaBool_obj_eq {E : CommAlgCat.{0} ℚ ⥤ Cat.{0, 0}} (s : StrongAction Ga E)
    (o : EquivariantFunctor (s.restrict gaToDR) (CategoryAction.trivial Ga boolFamily))
    (R : CommAlgCat.{0} ℚ) (g : (CommAlgCat.nilradicalReduction ℚ ⋙ Ga).obj R) (X : E.obj R) :
    (o.func R).obj X = (o.func R).obj (((s.act R).obj ⟨g⟩).obj X) := by
  obtain ⟨g', rfl⟩ := gaToDR_surjective R g
  exact le_antisymm (α := Bool) ((o.equiv R g').hom.app X).down.down
    ((o.equiv R g').inv.app X).down.down

/-- `oblv = id : Bool → Bool`, from the weak action underlying the trivial strong action of
`𝔾_a` to the trivial action. -/
def gaOblvBool : EquivariantFunctor ((CategoryAction.trivial
    (CommAlgCat.nilradicalReduction ℚ ⋙ Ga) boolFamily).restrict gaToDR)
    (CategoryAction.trivial Ga boolFamily) where
  func _ := 𝟭 _
  baseChange _ := Iso.refl _
  baseChange_id _ _ := ULift.ext _ _ (Subsingleton.elim _ _)
  baseChange_comp _ _ _ := ULift.ext _ _ (Subsingleton.elim _ _)
  equiv _ _ := Iso.refl _
  equiv_one _ _ := ULift.ext _ _ (Subsingleton.elim _ _)
  equiv_mul _ _ _ _ := ULift.ext _ _ (Subsingleton.elim _ _)
  equiv_baseChange _ _ _ := ULift.ext _ _ (Subsingleton.elim _ _)

/-- The strongly equivariant lift of a weakly equivariant `o : E → Bool`: `o` itself, with
`o(X) = o(X · ḡ)` from `θ_g` for a lift `g` of `ḡ`. -/
def gaLiftBool {E : CommAlgCat.{0} ℚ ⥤ Cat.{0, 0}} (s : StrongAction Ga E)
    (o : EquivariantFunctor (s.restrict gaToDR) (CategoryAction.trivial Ga boolFamily)) :
    EquivariantFunctor s
      (CategoryAction.trivial (CommAlgCat.nilradicalReduction ℚ ⋙ Ga) boolFamily) where
  func := o.func
  baseChange := o.baseChange
  baseChange_id := o.baseChange_id
  baseChange_comp := o.baseChange_comp
  equiv R g := NatIso.ofComponents (fun X => eqToIso (gaBool_obj_eq s o R g X))
    (fun _ => ULift.ext _ _ (Subsingleton.elim _ _))
  equiv_one _ _ := ULift.ext _ _ (Subsingleton.elim _ _)
  equiv_mul _ _ _ _ := ULift.ext _ _ (Subsingleton.elim _ _)
  equiv_baseChange _ _ _ := ULift.ext _ _ (Subsingleton.elim _ _)

/-- `L⁺(𝔤)-mod_S` for the additive group `K = 𝔾_a` over `S = Spec ℚ` (`𝔤 = Lie 𝔾_a = ℚ ≠ 0`)
relative to the constant family `Q = Bool` (two objects, `false ≤ true`): `E = Bool`, the trivial
strong action, `oblv = id`, the lift of `o` is `o` (`o(X · ḡ) = o(X)` through a lift of `ḡ` to
`𝔾_a(R)`, which exists as `R → R_red` is onto). `Bool` has no nonidentity automorphisms, so `𝔤`
acts by zero on every object and `E = Q`.
Catalogue: rt-def-l-mod-s-modules-arc-lie-algebra. -/
def gaArcLieModBool : ArcLieModCat Ga boolFamily where
  E := boolFamily
  strong := CategoryAction.trivial _ boolFamily
  oblv := gaOblvBool
  lift s o := gaLiftBool s o
  fac _ o := equivIsoMk (fun R => Functor.rightUnitor (o.func R))
    (fun _ _ _ => ULift.ext _ _ (Subsingleton.elim _ _))
    (fun _ _ => ULift.ext _ _ (Subsingleton.elim _ _))
  uniq _ _ _ θ := equivIsoMk
    (fun R => (Functor.rightUnitor _).symm ≪≫ appIso θ R ≪≫ Functor.rightUnitor _)
    (fun _ _ _ => ULift.ext _ _ (Subsingleton.elim _ _))
    (fun _ _ => ULift.ext _ _ (Subsingleton.elim _ _))

end GaBool

/-- For `K = 𝔾_a` (`𝔤 ≠ 0`) and the thin family `Q = Bool`, `L⁺(𝔤)-mod_S` is `Q`: every
`ArcLieModCat 𝔾_a Bool` has `E(R) ≃ Bool` (uniqueness of the universal object, against
`gaArcLieModBool`). Catalogue: rt-def-l-mod-s-modules-arc-lie-algebra. -/
theorem arcLieModCat_ga_bool (A : GroupPrestack.ArcLieModCat Ga boolFamily)
    (R : CommAlgCat.{0} ℚ) : Nonempty (A.E.obj R ≌ Bool) :=
  arcLieModCat_equivalent A gaArcLieModBool R

end LoopGroupActionSanity
