/-
Tests for the 2-category of finite linear categories: the finitely generated modules over a
finite-dimensional algebra as an object, what every object, 1-morphism and 2-morphism satisfies,
what is excluded, 1-morphisms that are not left exact or do not keep projectives, a linear functor
that is no 1-morphism, and the composition and structure cells on objects.
-/
import Canon.Lemmas.TensorCat.FiniteModules.Semisimple
import Canon.Morita.Rep
import Canon.TensorCat.LinCat
import Mathlib.CategoryTheory.Abelian.Exact
import Mathlib.LinearAlgebra.Dimension.Constructions

noncomputable section

namespace TensorCat.LinCat.Sanity

open CategoryTheory CategoryTheory.Limits Bicategory

universe w v u

variable {k : Type w} [Field k]

/-- The modules of finite dimension over the dual numbers are an object, and a category that is
not semisimple is allowed. -/
def dualNumberModules (k : Type u) [Field k] : LinCat.{u, u, u + 1} k :=
  { carrier := FGModuleCat.{u} (DualNumber k)
    isFiniteAbelian := FiniteModules.isFiniteAbelian_dualNumber k }

/-- The finite-dimensional vector spaces are an object. -/
theorem exists_vect (k : Type u) [Field k] :
    ∃ A : LinCat.{u, u, u + 1} k, A.carrier = FGModuleCat.{u} k :=
  ⟨{ carrier := FGModuleCat.{u} k, isFiniteAbelian := FiniteModules.isFiniteAbelian k k }, rfl⟩

/-- The category of this object is that of finitely generated modules over the dual numbers, and
it is not semisimple. -/
theorem exists_not_isSemisimple :
    ∃ A : LinCat.{0, 0, 1} ℚ, A.carrier = FGModuleCat.{0} (DualNumber ℚ) ∧
      ¬ IsSemisimple (FGModuleCat.{0} (DualNumber ℚ)) :=
  ⟨dualNumberModules ℚ, rfl, FiniteModules.not_isSemisimple_dualNumber ℚ⟩

/-- In every object the spaces of morphisms have finite dimension, every object has finite
length, there are enough projectives and finitely many simple objects. -/
theorem finite_conditions (A : LinCat.{w, v, u} k) :
    (∀ X Y : A, Module.Finite k (X ⟶ Y)) ∧ (∀ X : A, HasFiniteLength X) ∧
      EnoughProjectives A ∧ (∃ (n : ℕ) (S : Fin n → A), (∀ i, Simple (S i)) ∧
        ∀ X : A, Simple X → ∃ i, Nonempty (X ≅ S i)) :=
  ⟨A.isFiniteAbelian.finite_hom, A.isFiniteAbelian.hasFiniteLength,
    A.isFiniteAbelian.enoughProjectives, A.isFiniteAbelian.finite_simples⟩

/-- No object has a space of morphisms of countable dimension. -/
theorem not_exists_infinite_hom :
    ¬ ∃ (A : LinCat.{w, v, u} k) (X Y : A), Nonempty ((X ⟶ Y) ≃ₗ[k] (ℕ →₀ k)) := by
  rintro ⟨A, X, Y, ⟨e⟩⟩
  have := A.isFiniteAbelian.finite_hom X Y
  have : Module.Finite k (ℕ →₀ k) := Module.Finite.equiv e
  exact not_finite_iff_infinite.2 (inferInstance : Infinite ℕ)
    (Module.Finite.finite_basis (Finsupp.basisSingleOne (R := k)))

/-- The category of every object is abelian, for the addition of morphisms that it carries. -/
theorem exists_abelian (A : LinCat.{w, v, u} k) :
    ∃ a : Abelian A, a.toPreadditive = A.preadditive :=
  A.isFiniteAbelian.abelian

/-- An abelian category is balanced. -/
theorem balanced_of_abelian {C : Type u} [Category.{v} C] (a : Abelian C) : Balanced C :=
  inferInstance

/-- An abelian category has an object, the zero object. -/
theorem nonempty_of_abelian {C : Type u} [Category.{v} C] (a : Abelian C) : Nonempty C :=
  let ⟨Z, _⟩ := (inferInstance : HasZeroObject C).zero
  ⟨Z⟩

/-- So a map of an object that is mono and epi is invertible, which fails in a general linear
category. -/
theorem isIso_of_mono_of_epi (A : LinCat.{w, v, u} k) {X Y : A} (f : X ⟶ Y) [Mono f] [Epi f] :
    IsIso f := by
  obtain ⟨a, -⟩ := exists_abelian A
  have := balanced_of_abelian a
  exact CategoryTheory.isIso_of_mono_of_epi f

/-- The linear category without objects has finite-dimensional morphism spaces, finite lengths,
enough projectives and no simple object; it is not abelian and is not the category of an object,
since each of these has a zero object. -/
theorem not_isEmpty (A : LinCat.{w, v, u} k) : ¬ IsEmpty A := fun h => by
  obtain ⟨a, -⟩ := exists_abelian A
  obtain ⟨Z⟩ := nonempty_of_abelian a
  exact h.false Z

/-- A 1-morphism is linear and preserves finite colimits. -/
theorem hom_linear_preserves {A B : LinCat.{w, v, u} k} (F : A ⟶ B) {X Y : A} (f g : X ⟶ Y)
    (r : k) :
    F.functor.map (f + g) = F.functor.map f + F.functor.map g ∧
      F.functor.map (r • f) = r • F.functor.map f ∧ PreservesFiniteColimits F.functor := by
  obtain ⟨_, _, h⟩ := F.isRightExactLinear
  exact ⟨F.functor.map_add, F.functor.map_smul r f, h⟩

/-- Every right exact linear functor is a 1-morphism. -/
theorem exists_hom_of_functor {A B : LinCat.{w, v, u} k} (F : A ⥤ B) [F.Additive] [F.Linear k]
    [PreservesFiniteColimits F] : ∃ G : A ⟶ B, G.functor = F :=
  ⟨⟨F, inferInstance, inferInstance, inferInstance⟩, rfl⟩

/-- A functor that does not send a zero map to a zero map is not a 1-morphism. -/
theorem not_exists_hom_of_map_zero_ne {A B : LinCat.{w, v, u} k} (F : A ⥤ B) (X Y : A)
    (h : F.map (0 : X ⟶ Y) ≠ 0) : ¬ ∃ G : A ⟶ B, G.functor = F := by
  rintro ⟨G, rfl⟩
  have := G.isRightExactLinear.1
  exact h (G.functor.map_zero X Y)

/-- The zero functor, constant at a module with one element, is a 1-morphism, and it is not the
identity: it sends the free module of rank one to a zero object. -/
theorem exists_zero_hom :
    ∃ F : dualNumberModules ℚ ⟶ dualNumberModules ℚ,
      (∀ X, IsZero (F.functor.obj X)) ∧ IsEmpty (F ≅ 𝟙 (dualNumberModules ℚ)) := by
  have := FiniteModules.finite_dualNumber ℚ
  let Z : FGModuleCat.{0} (DualNumber ℚ) := FGModuleCat.of (DualNumber ℚ) PUnit
  have hZ : IsZero Z :=
    (FiniteModules.isZero_iff_subsingleton Z).2 (inferInstanceAs (Subsingleton PUnit))
  refine ⟨⟨(Functor.const _).obj Z, isRightExactLinear_const_of_isZero hZ⟩, fun _ => hZ,
    ⟨fun e => ?_⟩⟩
  let X : dualNumberModules ℚ := FGModuleCat.of (DualNumber ℚ) (DualNumber ℚ)
  have h : e.inv.natTrans.app X ≫ e.hom.natTrans.app X = 𝟙 X :=
    congrArg (fun η : 𝟙 (dualNumberModules ℚ) ⟶ 𝟙 (dualNumberModules ℚ) => η.natTrans.app X)
      e.inv_hom_id
  have h₀ : e.inv.natTrans.app X = 0 := hZ.eq_of_tgt _ _
  rw [h₀, Limits.zero_comp] at h
  exact one_ne_zero (LinearMap.congr_fun ((FiniteModules.hom_eq_zero_iff _).1 h.symm)
    (1 : DualNumber ℚ))

/-- The constant functor at the free module of rank one is not a 1-morphism. -/
theorem not_exists_hom_const :
    haveI := FiniteModules.finite_dualNumber ℚ
    ¬ ∃ G : dualNumberModules ℚ ⟶ dualNumberModules ℚ, G.functor =
      (Functor.const _).obj
        (FGModuleCat.of (DualNumber ℚ) (DualNumber ℚ) : dualNumberModules ℚ) := by
  have := FiniteModules.finite_dualNumber ℚ
  let X : dualNumberModules ℚ := FGModuleCat.of (DualNumber ℚ) (DualNumber ℚ)
  refine not_exists_hom_of_map_zero_ne ((Functor.const _).obj X) X X fun h => ?_
  have h' : 𝟙 X = 0 := h
  exact one_ne_zero (LinearMap.congr_fun ((FiniteModules.hom_eq_zero_iff _).1 h')
    (1 : DualNumber ℚ))

/-- The elements that `ε` kills, as a functor on the modules of finite dimension over the dual
numbers. -/
def epsKernel : FGModuleCat.{0} (DualNumber ℚ) ⥤ FGModuleCat.{0} (DualNumber ℚ) :=
  haveI := FiniteModules.finite_dualNumber ℚ
  haveI : IsNoetherianRing (DualNumber ℚ) := IsNoetherianRing.of_finite ℚ _
  { obj M := FGModuleCat.of (DualNumber ℚ)
      (LinearMap.ker (LinearMap.lsmul (DualNumber ℚ) M DualNumber.eps))
    map f := FGModuleCat.ofHom (f.hom.hom.restrict fun x hx => by
      have hx : (DualNumber.eps : DualNumber ℚ) • x = 0 := hx
      change (DualNumber.eps : DualNumber ℚ) • f.hom.hom x = 0
      rw [← LinearMap.map_smul, hx, map_zero]) }

/-- A linear functor need not be a 1-morphism: taking the elements that `ε` kills is linear, but it
does not send the projection of the free module of rank one to its quotient by `ε` to an
epimorphism, and so it is not right exact. -/
theorem exists_linear_not_hom :
    ∃ (A B : LinCat.{0, 0, 1} ℚ) (F : A ⥤ B), F.Additive ∧ F.Linear ℚ ∧
      ¬ ∃ G : A ⟶ B, G.functor = F := by
  have := FiniteModules.finite_dualNumber ℚ
  refine ⟨dualNumberModules ℚ, dualNumberModules ℚ, epsKernel, ⟨rfl⟩, ⟨fun _ _ => rfl⟩, ?_⟩
  rintro ⟨G, hG⟩
  obtain ⟨-, -, hc⟩ := G.isRightExactLinear
  rw [hG] at hc
  let g : FGModuleCat.of (DualNumber ℚ) (DualNumber ℚ) ⟶
      FGModuleCat.of (DualNumber ℚ) (DualNumber ℚ ⧸ Ideal.span {(DualNumber.eps : DualNumber ℚ)}) :=
    FGModuleCat.ofHom (Submodule.mkQ _)
  have hg : Epi g := FiniteModules.epi_of_surjective g (Submodule.mkQ_surjective _)
  have : PreservesFiniteColimits epsKernel := hc
  have hs := FiniteModules.surjective_of_epi (epsKernel.map g)
  let one : DualNumber ℚ ⧸ Ideal.span {(DualNumber.eps : DualNumber ℚ)} := Submodule.Quotient.mk 1
  have h1 : (DualNumber.eps : DualNumber ℚ) • one = 0 := by
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
    exact Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)
  obtain ⟨⟨x, hx⟩, h⟩ := hs ⟨one, h1⟩
  have hx : DualNumber.eps * x = 0 := hx
  have h2 : Submodule.Quotient.mk x = one := congrArg Subtype.val h
  obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.1 ((Submodule.Quotient.eq _).1 h2)
  have h3 : (DualNumber.eps : DualNumber ℚ) * (a * DualNumber.eps) = 0 := by
    rw [mul_left_comm, DualNumber.eps_mul_eps, mul_zero]
  rw [ha, mul_sub, hx, mul_one, zero_sub, neg_eq_zero] at h3
  exact one_ne_zero (congrArg TrivSqZeroExt.snd h3)

/-- The 2-morphisms are all the natural transformations. -/
theorem bijective_natTrans {A B : LinCat.{w, v, u} k} (F G : A ⟶ B) :
    Function.Bijective (fun α : F ⟶ G => α.natTrans) :=
  ⟨fun _ _ h => Hom₂.ext h, fun η => ⟨⟨η⟩, rfl⟩⟩

/-- In a composite of 1-morphisms the first acts first. -/
theorem comp_obj {A B E : LinCat.{w, v, u} k} (F : A ⟶ B) (G : B ⟶ E) (X : A) :
    (F ≫ G).functor.obj X = G.functor.obj (F.functor.obj X) ∧
      (𝟙 A : A ⟶ A).functor.obj X = X :=
  ⟨rfl, rfl⟩

/-- Whiskering on the left evaluates at the image, on the right applies the functor. -/
theorem whisker_app {A B E : LinCat.{w, v, u} k} {F F' : A ⟶ B} {G G' : B ⟶ E} (α : F ⟶ F')
    (β : G ⟶ G') (X : A) :
    (F ◁ β).natTrans.app X = β.natTrans.app (F.functor.obj X) ∧
      (α ▷ G).natTrans.app X = G.functor.map (α.natTrans.app X) :=
  ⟨rfl, rfl⟩

/-- Vertical composition is that of components, and the structure cells have identity
components. -/
theorem components {A B E D : LinCat.{w, v, u} k} {F F' F'' : A ⟶ B} (α : F ⟶ F')
    (β : F' ⟶ F'') (G : B ⟶ E) (H : E ⟶ D) (X : A) :
    (α ≫ β).natTrans.app X = α.natTrans.app X ≫ β.natTrans.app X ∧
      (α_ F G H).hom.natTrans.app X = 𝟙 (H.functor.obj (G.functor.obj (F.functor.obj X))) ∧
      (λ_ F).hom.natTrans.app X = 𝟙 (F.functor.obj X) ∧
      (ρ_ F).hom.natTrans.app X = 𝟙 (F.functor.obj X) :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- The dual numbers over the rationals, as a finite-dimensional algebra. -/
abbrev dualNumberAlg : Morita.FinAlg ℚ :=
  { toAlg2 := Morita.Alg2.of ℚ (DualNumber ℚ)
    finite := FiniteModules.finite_dualNumber ℚ }

/-- The simple module of the dual numbers, a bimodule over the field on the right. -/
def leftSimple : Morita.Bimodule ℚ (DualNumber ℚ) ℚ ℚ where
  lsmul := (Algebra.lsmul ℚ ℚ ℚ).comp (TrivSqZeroExt.fstHom ℚ ℚ ℚ)
  rsmul := Algebra.lsmul ℚ ℚ ℚ
  lsmul_rsmul a b x := smul_comm (TrivSqZeroExt.fst a) b x

/-- The simple module of the dual numbers, a bimodule over the field on the left. -/
def rightSimple : Morita.Bimodule ℚ ℚ (DualNumber ℚ) ℚ where
  lsmul := Algebra.lsmul ℚ ℚ ℚ
  rsmul := (Algebra.lsmul ℚ ℚ ℚ).comp (AlgHom.op (TrivSqZeroExt.fstHom ℚ ℚ ℚ))
  lsmul_rsmul a b x := smul_comm a (AlgHom.op (TrivSqZeroExt.fstHom ℚ ℚ ℚ) b) x

/-- Multiplication of rationals is balanced over the dual numbers acting through the
augmentation. -/
theorem mul_balanced (b : DualNumber ℚ) (x y : ℚ) :
    LinearMap.mul ℚ ℚ (rightSimple.rsmul (MulOpposite.op b) x) y =
      LinearMap.mul ℚ ℚ x (leftSimple.lsmul b y) :=
  show x * TrivSqZeroExt.fst b * y = x * (TrivSqZeroExt.fst b * y) from mul_assoc _ _ _

/-- The two simple modules have a tensor product over the dual numbers that is not zero. -/
theorem tmul_simple_ne_zero :
    Morita.Bimodule.tmul rightSimple leftSimple 1 1 ≠ 0 := fun h => by
  have h' := congrArg (Morita.Bimodule.Tensor.lift (LinearMap.mul ℚ ℚ) mul_balanced) h
  rw [Morita.Bimodule.Tensor.lift_tmul, map_zero, LinearMap.mul_apply', mul_one] at h'
  exact one_ne_zero h'

/-- The simple module of the dual numbers, as a bimodule from them to the field. -/
def augmentation : dualNumberAlg ⟶ Morita.FinAlg.unit ℚ :=
  ⟨Morita.BimoduleCat.of leftSimple, Module.Finite.self ℚ⟩

/-- The simple module of the dual numbers, as a bimodule from the field to them. -/
def inflation : Morita.FinAlg.unit ℚ ⟶ dualNumberAlg :=
  ⟨Morita.BimoduleCat.of rightSimple, Module.Finite.self ℚ⟩

/-- A 1-morphism need not send projective objects to projective ones: tensoring with the simple
module, from vector spaces to modules over the dual numbers, has only modules killed by `ε` as
values, and of these only zero is projective. -/
theorem exists_hom_not_projective :
    ∃ (A B : LinCat.{0, 0, 1} ℚ) (F : A ⟶ B) (P : A),
      Projective P ∧ ¬ Projective (F.functor.obj P) := by
  let F := (CategoryTheory.MoritaAlg.rep ℚ).map inflation
  let U : Morita.FinAlg.RightMod (Morita.FinAlg.unit ℚ) :=
    ⟨Morita.BimoduleCat.of (X := ℚ) (Morita.Bimodule.regular ℚ ℚ), Module.Finite.self ℚ⟩
  let D : Morita.FinAlg.RightMod dualNumberAlg :=
    ⟨Morita.BimoduleCat.of (X := DualNumber ℚ)
      { lsmul := Algebra.lsmul ℚ ℚ (DualNumber ℚ)
        rsmul := (Morita.Bimodule.regular ℚ (DualNumber ℚ)).rsmul
        lsmul_rsmul := fun c _ _ => (LinearMap.map_smul _ c _).symm },
      FiniteModules.finite_dualNumber ℚ⟩
  have : EnoughProjectives (Morita.FinAlg.RightMod (Morita.FinAlg.unit ℚ)) :=
    (Morita.FinAlg.isFiniteAbelian_rightMod (Morita.FinAlg.unit ℚ)).enoughProjectives
  let P : Morita.FinAlg.RightMod (Morita.FinAlg.unit ℚ) := Projective.over U
  suffices hG : ¬ Projective ((Morita.FinAlg.postcomp inflation).obj P) from
    ⟨_, _, F, P, Projective.projective_over U, hG⟩
  intro hproj
  let G := Morita.FinAlg.postcomp inflation
  obtain ⟨_, _, _⟩ := Morita.FinAlg.isRightExactLinear_postcomp inflation
  have killed : ∀ (N : Morita.FinAlg.RightMod (Morita.FinAlg.unit ℚ))
      (z : (G.obj N).obj.carrier),
      (G.obj N).obj.str.rsmul (MulOpposite.op DualNumber.eps) z = 0 := by
    intro N
    have hq : ∀ y : ℚ, rightSimple.rsmul (MulOpposite.op DualNumber.eps) y = 0 := fun y => by
      simp [rightSimple]
    exact LinearMap.congr_fun (Morita.Bimodule.Tensor.ext (g := 0) (LinearMap.ext₂ fun x y => by
      refine (Morita.Bimodule.tensor_rsmul_tmul _ _ _ x y).trans ?_
      have : rightSimple.rsmul (MulOpposite.op DualNumber.eps) y = (0 : ℚ) := hq y
      exact (congrArg _ this).trans (map_zero _)))
  have balanced : ∀ (b x y : ℚ), LinearMap.mul ℚ ℚ (U.obj.str.rsmul (MulOpposite.op b) x) y =
      LinearMap.mul ℚ ℚ x (rightSimple.lsmul b y) := fun b x y =>
    show x * b * y = x * (b * y) from mul_assoc _ _ _
  let t := Morita.Bimodule.tmul U.obj.str rightSimple 1 1
  have ht : t ≠ 0 := fun h => by
    have h' := congrArg (Morita.Bimodule.Tensor.lift (LinearMap.mul ℚ ℚ) balanced) h
    rw [Morita.Bimodule.Tensor.lift_tmul, map_zero, LinearMap.mul_apply', mul_one] at h'
    exact one_ne_zero h'
  let π : D ⟶ G.obj U := ObjectProperty.homMk (Morita.BimoduleCat.Hom.mk'
    ((TrivSqZeroExt.fstHom ℚ ℚ ℚ).toLinearMap.smulRight t)
    ⟨fun c x => by
      refine Eq.trans ?_ (Morita.FinAlg.lsmul_unit (G.obj U) c _).symm
      exact LinearMap.map_smul _ c x,
    fun b x => by
      refine Eq.trans ?_ (LinearMap.map_smul _ (TrivSqZeroExt.fst x) t).symm
      have h₁ : (G.obj U).obj.str.rsmul b t = TrivSqZeroExt.fst b.unop • t := by
        refine (Morita.Bimodule.tensor_rsmul_tmul _ _ b (1 : ℚ) (1 : ℚ)).trans ?_
        refine (congrArg (Morita.Bimodule.tmul U.obj.str rightSimple (1 : ℚ))
          (show rightSimple.rsmul b (1 : ℚ) = TrivSqZeroExt.fst b.unop • (1 : ℚ) by
            simp [rightSimple])).trans (LinearMap.map_smul _ _ _)
      exact (mul_smul _ _ _).trans (congrArg _ h₁.symm)⟩)
  have hspan : ∀ x y : ℚ, Morita.Bimodule.tmul U.obj.str rightSimple x y = (x * y) • t :=
    fun x y => by
      have e := Morita.Bimodule.tmul_rsmul (s := U.obj.str) (t := rightSimple) x (1 : ℚ) y
      calc Morita.Bimodule.tmul U.obj.str rightSimple x y
          = Morita.Bimodule.tmul U.obj.str rightSimple (1 * x) y := by rw [one_mul]
        _ = Morita.Bimodule.tmul U.obj.str rightSimple 1 ((x * y) • 1) :=
          e.trans (congrArg _ (mul_one (x * y)).symm)
        _ = (x * y) • t := LinearMap.map_smul _ _ _
  have hπ : Epi π := ⟨fun g h hgh => ObjectProperty.hom_ext _ (Morita.BimoduleCat.Hom.ext
    (Morita.Bimodule.Tensor.ext (LinearMap.ext₂ fun x y => by
      have hxy := hspan x y
      have hg := congrArg (fun w => w.hom (TrivSqZeroExt.inl ((fun a b : ℚ => a * b) x y) :
        DualNumber ℚ)) hgh
      exact (congrArg g.hom hxy).trans (hg.trans (congrArg h.hom hxy).symm))))⟩
  have : EnoughProjectives (Morita.FinAlg.RightMod (Morita.FinAlg.unit ℚ)) := inferInstance
  let φ : G.obj P ⟶ G.obj U := G.map (Projective.π U)
  have hφ : Epi φ := G.map_epi (Projective.π U)
  have hzero : φ = 0 := by
    rw [← Projective.factorThru_comp φ π]
    refine ObjectProperty.hom_ext _ (Morita.BimoduleCat.Hom.ext (LinearMap.ext fun z => ?_))
    let u := Projective.factorThru φ π
    let d : DualNumber ℚ := u.hom z
    have h₁ : d * DualNumber.eps = 0 :=
      ((u.hom.2.2 (MulOpposite.op DualNumber.eps) z).symm.trans
        (congrArg u.hom (killed _ z))).trans (LinearMap.map_zero _)
    have h₂ : TrivSqZeroExt.fst d = 0 := by
      simpa [TrivSqZeroExt.snd_mul] using congrArg TrivSqZeroExt.snd h₁
    exact (congrArg (fun c : ℚ => c • t) h₂).trans (zero_smul ℚ t)
  have hid : 𝟙 (G.obj U) = 0 :=
    (cancel_epi φ).1 (by rw [hzero, zero_comp, zero_comp])
  exact ht (congrArg (fun w => w.hom t) hid)

/-- A 1-morphism need not be exact: tensoring with the simple module of the dual numbers, from
their modules to vector spaces, does not send the simple module to zero and sends its inclusion
in the free module of rank one to zero. In particular it is no equivalence and no zero functor. -/
theorem exists_hom_not_exact :
    ∃ (A B : LinCat.{0, 0, 1} ℚ) (F : A ⟶ B) (X Y : A) (g : X ⟶ Y),
      Mono g ∧ F.functor.map g = 0 ∧ ¬ IsZero (F.functor.obj X) := by
  let S : Morita.FinAlg.RightMod dualNumberAlg :=
    ⟨Morita.BimoduleCat.of rightSimple, Module.Finite.self ℚ⟩
  let P : Morita.FinAlg.RightMod dualNumberAlg :=
    ⟨Morita.BimoduleCat.of (X := DualNumber ℚ)
      { lsmul := Algebra.lsmul ℚ ℚ (DualNumber ℚ)
        rsmul := (Morita.Bimodule.regular ℚ (DualNumber ℚ)).rsmul
        lsmul_rsmul := fun c _ _ => (LinearMap.map_smul _ c _).symm },
      FiniteModules.finite_dualNumber ℚ⟩
  let g : S ⟶ P := ObjectProperty.homMk (Morita.BimoduleCat.Hom.mk'
    (LinearMap.toSpanSingleton ℚ (DualNumber ℚ) DualNumber.eps)
    ⟨fun c x => smul_assoc c x (DualNumber.eps : DualNumber ℚ),
      fun b x => show (x * TrivSqZeroExt.fst b.unop) • (DualNumber.eps : DualNumber ℚ) =
          (x • DualNumber.eps) * b.unop from
        TrivSqZeroExt.ext (by simp) (by simp [mul_comm])⟩)
  refine ⟨_, _, (CategoryTheory.MoritaAlg.rep ℚ).map augmentation, S, P, g, ⟨fun u v h => ?_⟩,
    ?_, fun hz => ?_⟩
  · refine ObjectProperty.hom_ext _ (Morita.BimoduleCat.Hom.ext (LinearMap.ext fun x => ?_))
    have hx : (u.hom x : ℚ) • (DualNumber.eps : DualNumber ℚ) = (v.hom x : ℚ) • DualNumber.eps :=
      congrArg (fun w => w.hom x) h
    simpa using congrArg TrivSqZeroExt.snd hx
  · have key : ∀ n m : ℚ, Morita.Bimodule.tmul P.obj.str augmentation.obj.str
        (n • (DualNumber.eps : DualNumber ℚ)) m = 0 := fun n m => by
      have h := Morita.Bimodule.tmul_rsmul (s := P.obj.str) (t := augmentation.obj.str)
        (DualNumber.eps : DualNumber ℚ) (n • (1 : DualNumber ℚ)) m
      have h₁ : P.obj.str.rsmul (MulOpposite.op (DualNumber.eps : DualNumber ℚ))
          (n • (1 : DualNumber ℚ)) = n • (DualNumber.eps : DualNumber ℚ) :=
        show (n • (1 : DualNumber ℚ)) * DualNumber.eps = _ by simp
      have h₂ : augmentation.obj.str.lsmul (DualNumber.eps : DualNumber ℚ) m = (0 : ℚ) :=
        show TrivSqZeroExt.fst (DualNumber.eps : DualNumber ℚ) * m = (0 : ℚ) by simp
      exact ((congrArg (fun z => Morita.Bimodule.tmul P.obj.str augmentation.obj.str z m)
        h₁.symm).trans h).trans ((congrArg _ h₂).trans (map_zero _))
    exact ObjectProperty.hom_ext _ (Morita.BimoduleCat.Hom.ext (Morita.Bimodule.Tensor.ext
      (LinearMap.ext₂ key)))
  · exact tmul_simple_ne_zero (congrArg (fun w => w.hom
      (Morita.Bimodule.tmul rightSimple leftSimple (1 : ℚ) (1 : ℚ)))
      (hz.eq_of_src (𝟙 _) 0) :)

end TensorCat.LinCat.Sanity

end
