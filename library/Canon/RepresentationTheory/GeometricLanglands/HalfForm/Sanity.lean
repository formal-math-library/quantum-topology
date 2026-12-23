import Canon.RepresentationTheory.GeometricLanglands.HalfForm
import Mathlib.CategoryTheory.Action.Concrete
import Mathlib.CategoryTheory.Monoidal.Discrete
import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.LinearAlgebra.Contraction
import Mathlib.NumberTheory.Real.Irrational

universe u

open CategoryTheory MonoidalCategory

namespace HalfFormSanity

/-- Right duals in the discrete monoidal category of a group: the dual of `g` is `g⁻¹`. -/
instance discreteExactPairing {G : Type} [Group G] (g : Discrete G) :
    ExactPairing g (Discrete.mk g.as⁻¹) where
  coevaluation' := Discrete.eqToHom (mul_inv_cancel g.as).symm
  evaluation' := Discrete.eqToHom (inv_mul_cancel g.as)
  coevaluation_evaluation' := Subsingleton.elim _ _
  evaluation_coevaluation' := Subsingleton.elim _ _

/-- Every object of the discrete monoidal category of a group has a right dual. -/
instance discreteHasRightDual {G : Type} [Group G] (g : Discrete G) : HasRightDual g :=
  ⟨Discrete.mk g.as⁻¹⟩

/-- Classes of line bundles on `Bun_G`: a degree away from the base point and a fibre weight. -/
abbrev Deg := Multiplicative (ℤ × ℤ)

/-- The fibre at the trivial bundle: the fibre weight. -/
abbrev fibreAt : Discrete Deg ⥤ Discrete (Multiplicative ℤ) :=
  Discrete.monoidalFunctor (AddMonoidHom.toMultiplicative (AddMonoidHom.snd ℤ ℤ))

/-- The pullback from the point: a line of weight `w` goes to the class `(0, w)`. -/
abbrev fromPoint : Discrete (Multiplicative ℤ) ⥤ Discrete Deg :=
  Discrete.monoidalFunctor (AddMonoidHom.toMultiplicative (AddMonoidHom.inr ℤ ℤ))

/-- `x₀^*ω̃ = 𝟙`: the normalized canonical bundle has trivial fibre at the trivial bundle. -/
theorem normalizedDeterminant_fibre :
    fibreAt.obj (normalizedDeterminant fromPoint fibreAt ⟨Multiplicative.ofAdd (3, 5)⟩) = 𝟙_ _ :=
  rfl

/-- Away from the base point `ω̃` keeps the degree of `ω`. -/
theorem normalizedDeterminant_degree :
    (normalizedDeterminant fromPoint fibreAt ⟨Multiplicative.ofAdd (3, 5)⟩).as =
      Multiplicative.ofAdd (3, 0) :=
  rfl

/-- A pullback doubling degrees. -/
abbrev double : Discrete (Multiplicative ℤ) ⥤ Discrete (Multiplicative ℤ) :=
  Discrete.monoidalFunctor (powMonoidHom 2)

/-- `Pf_L` of degree `1`, a square root of `ν` of degree `2`. -/
def pf : Discrete PUnit.{1} ⥤ SquareRoot (⟨Multiplicative.ofAdd 2⟩ : Discrete (Multiplicative ℤ)) :=
  Discrete.functor fun _ => ⟨⟨Multiplicative.ofAdd 1⟩, Discrete.eqToIso rfl⟩

/-- `λ⁰_L ⊗ λ⁰_L = f^*ν`: the pulled-back Pfaffian is a half of `f^*ν`. -/
theorem pfaffianPullback_sq :
    pfaffianPullback double pf ⟨⟨⟩⟩ ⊗ pfaffianPullback double pf ⟨⟨⟩⟩ =
      double.obj ⟨Multiplicative.ofAdd 2⟩ :=
  rfl

/-- `λ⁰_L` has the pulled-back degree `2 = 2 · deg Pf_L`. -/
theorem pfaffianPullback_degree :
    (pfaffianPullback double pf ⟨⟨⟩⟩).as = Multiplicative.ofAdd 2 :=
  rfl

/-- `λ⁰ : ω^{1/2} ⥤ ω̃^{1/2}` sends `L` to the half-form of degree `2` of `ω̃` of degree `4`. -/
theorem halfFormFunctor_root :
    ((halfFormFunctor double pf (Discrete.eqToIso rfl :
      double.obj ⟨Multiplicative.ofAdd 2⟩ ≅ ⟨Multiplicative.ofAdd 4⟩)).obj ⟨⟨⟩⟩).root =
        ⟨Multiplicative.ofAdd 2⟩ :=
  rfl

/-- Degrees modulo `2`: classes of `μ₂`-torsors. -/
abbrev Z2 := Multiplicative (ZMod 2)

/-- The nontrivial `μ₂`-torsor `ℓ^Spin_E` (a square root of `𝟙` of class `1`). -/
def ellSpin : Discrete PUnit.{1} ⥤ SquareRoot (𝟙_ (Discrete Z2)) :=
  Discrete.functor fun _ => ⟨⟨Multiplicative.ofAdd 1⟩, Discrete.eqToIso rfl⟩

/-- `ℓ̃⁰` along an isomorphism keeps the nontrivial torsor nontrivial. -/
theorem spinPullback_id_root :
    ((spinPullback (Discrete.monoidalFunctor (MonoidHom.id Z2)) ellSpin).obj ⟨⟨⟩⟩).root =
      ⟨Multiplicative.ofAdd 1⟩ :=
  rfl

/-- `ℓ̃⁰` along a map killing the class is the trivial torsor. -/
theorem spinPullback_trivial_root :
    ((spinPullback (Discrete.monoidalFunctor (1 : Z2 →* Z2)) ellSpin).obj ⟨⟨⟩⟩).root = 𝟙_ _ :=
  rfl

/-- The trivial twist on one torsor and one theta characteristic. -/
def trivTwist : TorsorTwist (Discrete PUnit.{1}) PUnit.{1} where
  tw _ _ := 𝟭 _
  mul _ _ _ := Functor.leftUnitor _
  one _ := Iso.refl _
  mul_assoc _ _ _ _ _ := Subsingleton.elim _ _
  one_mul _ _ _ := Subsingleton.elim _ _
  mul_one _ _ _ := Subsingleton.elim _ _

/-- Any two `λ`-structures agree on objects up to isomorphism in `μ∞tors^θ`. -/
theorem halfFormFunctor_obj_iso {C B Θ : Type*} [Category C] [MonoidalCategory C]
    [BraidedCategory C] [Category B] {T : TorsorTwist B Θ} {ell : B ⥤ TorsionSquareRoot (𝟙_ C)}
    {ω : C} {lam0 : Θ → SquareRoot ω} (Λ Λ' : T.HalfFormFunctor ell lam0) (x : T.Obj) :
    Nonempty (Λ.toFunctor.obj x ≅ Λ'.toFunctor.obj x) :=
  ⟨Λ.objIso x ≪≫ (Λ'.objIso x).symm⟩

/-- Degenerate case: with no theta characteristics there is a `λ`, the empty functor. -/
theorem halfFormFunctor_nonempty_of_isEmpty {C B Θ : Type*} [Category C] [MonoidalCategory C]
    [BraidedCategory C] [Category B] [IsEmpty Θ] (T : TorsorTwist B Θ)
    (ell : B ⥤ TorsionSquareRoot (𝟙_ C)) {ω : C} (lam0 : Θ → SquareRoot ω) :
    Nonempty (T.HalfFormFunctor ell lam0) :=
  ⟨{ toFunctor :=
      { obj := fun x => isEmptyElim x.theta
        map := fun {x} _ => isEmptyElim x.theta
        map_id := fun x => isEmptyElim x.theta
        map_comp := fun {x} _ _ => isEmptyElim x.theta }
     objIso := fun x => isEmptyElim x.theta
     map_vertical := fun L => isEmptyElim L }⟩

/-- `ℓ_E · λ⁰_L` sits at the level of `ℓ_E`. -/
theorem mulSquareRoot_level {C : Type*} [Category C] [MonoidalCategory C] [BraidedCategory C]
    {ω : C} (A : TorsionSquareRoot (𝟙_ C)) (l : SquareRoot ω) :
    (A.mulSquareRoot l).level = A.level :=
  rfl

/-- Lines over `ℚ`. -/
abbrev Q := ModuleCat.{0} ℚ

/-- The unit `2 ∈ ℚˣ`. -/
def two : ℚˣ := Units.mk0 2 two_ne_zero

/-- Multiplication by a unit `c`. -/
def unitSmul (X : Q) (c : ℚˣ) : X ≅ X where
  hom := (c : ℚ) • 𝟙 X
  inv := ((c⁻¹ : ℚˣ) : ℚ) • 𝟙 X
  hom_inv_id := by
    rw [Linear.smul_comp, Linear.comp_smul, Category.id_comp, smul_smul, ← Units.val_mul,
      mul_inv_cancel, Units.val_one, one_smul]
  inv_hom_id := by
    rw [Linear.smul_comp, Linear.comp_smul, Category.id_comp, smul_smul, ← Units.val_mul,
      inv_mul_cancel, Units.val_one, one_smul]

/-- `ℓ_E = (𝟙, 1, φ_c)` with `φ_c = c · can : 𝟙^{⊗ 2} ≅ 𝟙^{⊗ 1}`. -/
def ellQ (c : ℚˣ) : Discrete PUnit.{1} ⥤ TorsionSquareRoot (𝟙_ Q) :=
  Discrete.functor fun _ =>
    ⟨𝟙_ Q, 1, Nat.one_pos, leftTensorPowUnit 2 ≪≫ unitSmul _ c ≪≫ (leftTensorPowUnit 1).symm⟩

/-- `λ⁰_L = 𝟙`, a square root of `ω̃ = 𝟙` through the unitor. -/
def lamQ : PUnit.{1} → SquareRoot (𝟙_ Q) := fun _ => SquareRoot.unit

/-- `ℓ_E · λ⁰_L` for `ℓ_E = (𝟙, 1, φ_c)`. -/
abbrev prodQ (c : ℚˣ) : TorsionSquareRoot (𝟙_ Q) :=
  ((ellQ c).obj ⟨⟨⟩⟩).mulSquareRoot SquareRoot.unit

/-- A non-discrete model: `λ = ℓ_E · λ⁰_L` over `ℚ`, `ℓ_E` with `φ = c · can`. -/
def halfFormModel (c : ℚˣ) : trivTwist.HalfFormFunctor (ellQ c) lamQ where
  toFunctor := (Functor.const _).obj (prodQ c)
  objIso _ := Iso.refl _
  map_vertical _ E E' f := by
    obtain ⟨⟨⟩⟩ := E
    obtain ⟨⟨⟩⟩ := E'
    obtain rfl : f = 𝟙 _ := Subsingleton.elim _ _
    rw [CategoryTheory.Functor.map_id]
    change 𝟙 _ ≫ 𝟙 _ = 𝟙 _ ≫ 𝟙 (𝟙_ Q) ▷ (𝟙_ Q)
    rw [id_whiskerRight]

/-- `λ` exists at the nontrivial `ℓ_E` with `φ = 2 · can` (not an identity). -/
theorem nonempty_halfFormFunctor : Nonempty (trivTwist.HalfFormFunctor (ellQ two) lamQ) :=
  ⟨halfFormModel two⟩

/-- The identification of `ℓ_E · λ⁰_L` is linear in that of `ℓ_E`: `φ_{prod} = c · φ_{prod, 1}`. -/
theorem prodQ_iso_hom (c : ℚˣ) : (prodQ c).iso.hom = (c : ℚ) • (prodQ 1).iso.hom := by
  simp only [prodQ, ellQ, TorsionSquareRoot.mulSquareRoot, Discrete.functor_obj_eq_as,
    Iso.trans_hom, tensorIso_hom, unitSmul, Units.val_one, one_smul, Iso.symm_hom,
    tensorHom_def, Linear.smul_comp, Linear.comp_smul, MonoidalLinear.smul_whiskerRight,
    Category.id_comp, Category.assoc]
  rfl

/-- The power `φ^{⊗ k}` of `c · φ` is `c^k · φ^{⊗ k}`. -/
theorem powIso_hom_smul {K R : Q} {n : ℕ} (hn : 0 < n)
    (φ ψ : leftTensorPow R (2 * n) ≅ leftTensorPow K n) (c : ℚ) (h : φ.hom = c • ψ.hom) :
    ∀ k, (TorsionSquareRoot.powIso ⟨R, n, hn, φ⟩ k).hom =
      c ^ k • (TorsionSquareRoot.powIso ⟨R, n, hn, ψ⟩ k).hom
  | 0 => by rw [pow_zero, one_smul]; rfl
  | k + 1 => by
    simp only [TorsionSquareRoot.powIso, Iso.trans_hom, tensorIso_hom, Iso.symm_hom,
      powIso_hom_smul hn φ ψ c h k, h, tensorHom_def, MonoidalLinear.smul_whiskerRight,
      MonoidalLinear.whiskerLeft_smul, Linear.smul_comp, Linear.comp_smul, smul_smul, pow_succ']

/-- `(a · 𝟙)^{⊗ n} = aⁿ · 𝟙`. -/
theorem leftTensorPowMap_smul_id (X : Q) (a : ℚ) :
    ∀ n, leftTensorPowMap (a • 𝟙 X) n = a ^ n • 𝟙 (leftTensorPow X n)
  | 0 => by rw [pow_zero, one_smul]; rfl
  | n + 1 => by
    show leftTensorPowMap (a • 𝟙 X) n ⊗ₘ (a • 𝟙 X) = _
    rw [leftTensorPowMap_smul_id X a n, tensorHom_def, MonoidalLinear.smul_whiskerRight,
      MonoidalLinear.whiskerLeft_smul, Linear.smul_comp, Linear.comp_smul, smul_smul,
      id_whiskerRight, whiskerLeft_id, Category.id_comp, ← pow_succ]
    rfl

/-- Every endomorphism of `𝟙 ⊗ 𝟙` over `ℚ` is a scalar. -/
theorem exists_eq_smul_id (f : (𝟙_ Q ⊗ 𝟙_ Q : Q) ⟶ 𝟙_ Q ⊗ 𝟙_ Q) :
    ∃ a : ℚ, f = a • 𝟙 _ := by
  obtain ⟨a, e⟩ : ∃ a : ℚ, (λ_ (𝟙_ Q)).inv ≫ f ≫ (λ_ (𝟙_ Q)).hom = a • 𝟙 (𝟙_ Q) :=
    ⟨((λ_ (𝟙_ Q)).inv ≫ f ≫ (λ_ (𝟙_ Q)).hom).hom (1 : ℚ), ModuleCat.hom_ext
      (LinearMap.ext_ring (by show _ = (_ : ℚ) • (1 : ℚ); rw [smul_eq_mul, mul_one]))⟩
  refine ⟨a, ?_⟩
  calc f = (λ_ (𝟙_ Q)).hom ≫ ((λ_ (𝟙_ Q)).inv ≫ f ≫ (λ_ (𝟙_ Q)).hom) ≫ (λ_ (𝟙_ Q)).inv := by
        simp only [Iso.hom_inv_id_assoc, Category.assoc, Iso.hom_inv_id, Category.comp_id]
    _ = _ := by rw [e, Linear.smul_comp, Linear.comp_smul, Category.id_comp, Iso.hom_inv_id]

/-- No rational `a` has `a^{2m} = 2^m`, `m > 0`. -/
theorem pow_two_mul_ne (a : ℚ) {m : ℕ} (hm : 0 < m) : a ^ (2 * m) ≠ 2 ^ m := by
  intro h
  rw [pow_mul] at h
  have h2 : a ^ 2 = 2 :=
    (pow_left_inj₀ (sq_nonneg a) zero_le_two hm.ne').1 h
  have hr : ((a : ℝ)) ^ 2 = 2 := by exact_mod_cast h2
  apply irrational_sqrt_two.ne_rat |a|
  rw [Rat.cast_abs, ← Real.sqrt_sq_eq_abs, hr]

/-- `ℓ_E · λ⁰_L` at `φ = 2 · can` is not isomorphic in `μ∞tors^θ` to the one at `φ = can`. -/
theorem isEmpty_prodQ_iso : IsEmpty (prodQ two ≅ prodQ 1) := by
  refine ⟨fun e => ?_⟩
  obtain ⟨a, ha⟩ := exists_eq_smul_id e.hom.iso.hom
  obtain ⟨m, hm, hc⟩ := e.hom.compat
  have hp : ∀ k, ((prodQ two).powIso k).hom = ((two : ℚˣ) : ℚ) ^ k • ((prodQ 1).powIso k).hom :=
    powIso_hom_smul Nat.one_pos (prodQ two).iso (prodQ 1).iso _ (prodQ_iso_hom two)
  have hmap : leftTensorPowMap e.hom.iso.hom (2 * m) =
      a ^ (2 * m) • 𝟙 (leftTensorPow (𝟙_ Q ⊗ 𝟙_ Q) (2 * m)) :=
    (congrArg (fun g => leftTensorPowMap g (2 * m)) ha).trans (leftTensorPowMap_smul_id _ a _)
  have hl : ((prodQ two).levelIso m (one_dvd m)).hom =
      ((two : ℚˣ) : ℚ) ^ (m / 1) • ((prodQ 1).levelIso m (one_dvd m)).hom := by
    simp only [TorsionSquareRoot.levelIso, Iso.trans_hom, hp]
    erw [Linear.smul_comp, Linear.comp_smul]
    rfl
  have key := hc m (one_dvd m) (one_dvd m) dvd_rfl
  rw [hmap, hl] at key
  let E := (prodQ 1).levelIso m (one_dvd m) ≪≫ leftTensorPowUnit m
  have key' : (a ^ (2 * m) • 𝟙 _) ≫ E.hom = ((two : ℚˣ) : ℚ) ^ (m / 1) • E.hom := by
    simp only [E, Iso.trans_hom]
    rw [← Category.assoc]
    erw [key]
    rw [Linear.smul_comp]
  have h3 : a ^ (2 * m) • 𝟙 (𝟙_ Q) = ((two : ℚˣ) : ℚ) ^ (m / 1) • 𝟙 (𝟙_ Q) := by
    have := congrArg (E.inv ≫ ·) key'
    simpa only [Linear.smul_comp, Linear.comp_smul, Category.id_comp, Iso.inv_hom_id] using this
  have h4 := congrArg (fun g => g.hom (1 : ℚ)) h3
  simp only [ModuleCat.hom_smul, ModuleCat.hom_id, LinearMap.smul_apply, LinearMap.id_apply,
    smul_eq_mul, mul_one, Nat.div_one] at h4
  exact pow_two_mul_ne a hm h4

/-- A `λ` whose value carries `φ = can` where `ℓ_E` has `φ = 2 · can` is rejected: the
identification of `λ_{E.L}` is pinned, not only its line. -/
theorem halfFormFunctor_wrong_phi (Λ : trivTwist.HalfFormFunctor (ellQ two) lamQ)
    (x : trivTwist.Obj) : IsEmpty (Λ.toFunctor.obj x ≅ prodQ 1) :=
  ⟨fun e => isEmpty_prodQ_iso.false ((Λ.objIso x).symm ≪≫ e)⟩

/-- The sign `Z/2 → ±1`, `γ ↦ (-1)^γ`. -/
def sgnZ2 : Z2 →* ℤˣ where
  toFun g := (-1) ^ (Multiplicative.toAdd g).val
  map_one' := by decide
  map_mul' := by decide

/-- `±1` acting on a `μ∞`-torsor over `ℚ` by `(±1) · id`, a morphism of `μ∞tors^θ` since
`(±1)^{2N} = 1`. -/
def signEnd (x : TorsionSquareRoot (𝟙_ Q)) : ℤˣ →* End x where
  toFun u := ⟨unitSmul x.root (Units.map (Int.castRingHom ℚ).toMonoidHom u), 1, Nat.one_pos,
    fun N _ _ _ => by
      have h : (((Units.map (Int.castRingHom ℚ).toMonoidHom u : ℚˣ)) : ℚ) ^ (2 * N) = 1 := by
        rcases Int.units_eq_one_or u with rfl | rfl <;> simp [pow_mul]
      rw [unitSmul, leftTensorPowMap_smul_id, h, one_smul, Category.id_comp]⟩
  map_one' := TorsionSquareRoot.Hom.ext (Iso.ext (show ((_ : ℚˣ) : ℚ) • 𝟙 _ = 𝟙 _ by
    rw [map_one, Units.val_one, one_smul]))
  map_mul' u v := TorsionSquareRoot.Hom.ext (Iso.ext (show ((_ : ℚˣ) : ℚ) • 𝟙 _ =
      (((_ : ℚˣ) : ℚ) • 𝟙 _) ≫ (((_ : ℚˣ) : ℚ) • 𝟙 _) by
    rw [map_mul, Units.val_mul, Linear.smul_comp, Linear.comp_smul, Category.id_comp, smul_smul,
      mul_comm]))

/-- The identity twist on a groupoid `B`, one theta characteristic. -/
def idTwist (B : Type*) [Category B] : TorsorTwist B PUnit.{1} where
  tw _ _ := 𝟭 _
  mul _ _ _ := Functor.leftUnitor _
  one _ := Iso.refl _
  mul_assoc _ _ _ _ _ := rfl
  one_mul _ _ _ := Category.comp_id _
  mul_one _ _ _ := Category.comp_id _

/-- `ℓ` on `B = SingleObj (Z/2)`: the generator acts on `ℓ_E = (𝟙, 1, 2 · can)` by `-1`. -/
def ellSign : SingleObj Z2 ⥤ TorsionSquareRoot (𝟙_ Q) :=
  SingleObj.functor ((signEnd ((ellQ two).obj ⟨⟨⟩⟩)).comp sgnZ2)

/-- Forgetting the theta characteristic: `(idTwist B).Obj ⥤ B`. -/
def idTwistTors (B : Type*) [Category B] : (idTwist B).Obj ⥤ B where
  obj x := x.tors
  map f := f
  map_id _ := rfl
  map_comp {x y _} f g := congrArg (CategoryStruct.comp (show x.tors ⟶ y.tors from f))
    (Category.comp_id (show y.tors ⟶ _ from g))

/-- A model of `λ` with non-identity morphisms: the generator of `Z/2` acts on
`λ_{E.L} = ℓ_E · λ⁰_L` by `-1`. -/
def halfFormSignModel : (idTwist (SingleObj Z2)).HalfFormFunctor ellSign lamQ where
  toFunctor := idTwistTors _ ⋙ SingleObj.functor ((signEnd (prodQ two)).comp sgnZ2)
  objIso _ := Iso.refl _
  map_vertical L E E' f := by
    have e : (f ≫ ((idTwist (SingleObj Z2)).one L).hom.app E' : E ⟶ E') = f :=
      Category.comp_id f
    change ((((Units.map (Int.castRingHom ℚ).toMonoidHom
        (sgnZ2 (f ≫ ((idTwist (SingleObj Z2)).one L).hom.app E' : E ⟶ E')) : ℚˣ)) : ℚ) • 𝟙 _) ≫
        𝟙 _ = 𝟙 _ ≫ ((((Units.map (Int.castRingHom ℚ).toMonoidHom (sgnZ2 f) : ℚˣ)) : ℚ) •
          𝟙 (𝟙_ Q)) ▷ (𝟙_ Q)
    rw [e, MonoidalLinear.smul_whiskerRight, id_whiskerRight, Category.id_comp, Category.comp_id]
    rfl

/-- The object `E.L` of the model. -/
abbrev signPt : (idTwist (SingleObj Z2)).Obj := ⟨SingleObj.star _, ⟨⟩⟩

/-- The generator of `Z/2` as an automorphism of `E.L`. -/
abbrev signGen : signPt ⟶ signPt := (Multiplicative.ofAdd 1 : Z2)

/-- `λ` sends the generator to `-1 ≠ id`, so `signGen` is not an identity either. -/
theorem halfFormSignModel_map_ne :
    halfFormSignModel.toFunctor.map signGen ≠ 𝟙 _ ∧ signGen ≠ 𝟙 signPt := by
  have h : halfFormSignModel.toFunctor.map signGen ≠ 𝟙 _ := fun h => by
    have hs : sgnZ2 (Multiplicative.ofAdd 1) = -1 := by decide
    have e : (halfFormSignModel.toFunctor.map signGen).iso.hom = (-1 : ℚ) • 𝟙 _ := by
      change (((Units.map (Int.castRingHom ℚ).toMonoidHom (sgnZ2 (Multiplicative.ofAdd 1)) :
        ℚˣ)) : ℚ) • 𝟙 _ = _
      rw [hs]
      congr 1
    have e0 : ((-1 : ℚ) • 𝟙 (𝟙_ Q ⊗ 𝟙_ Q : Q)) = 𝟙 _ :=
      e.symm.trans (congrArg (fun f => (TorsionSquareRoot.Hom.iso f).hom) h)
    have e' : (-1 : ℚ) • 𝟙 (𝟙_ Q) = 𝟙 (𝟙_ Q) := by
      have := congrArg (fun f => (λ_ (𝟙_ Q)).inv ≫ f ≫ (λ_ (𝟙_ Q)).hom) e0
      simpa only [Linear.smul_comp, Linear.comp_smul, Category.id_comp, Iso.inv_hom_id] using this
    have e'' : (-1 : ℚ) = 1 := by
      simpa using congrArg (fun g => g.hom (1 : ℚ)) e'
    norm_num at e''
  exact ⟨h, fun h' => h (by rw [h', CategoryTheory.Functor.map_id])⟩

/-- The anti-canonical `λ` is rejected: no `λ` over `ℓ = ellSign` (the generator of `Aut(E)`
acting on `ℓ_E` by `-1`) is trivial on the generator, whatever its `objIso`; in particular not
the constant functor at `ℓ_E · λ⁰_L` with `objIso` the identity. -/
theorem halfFormFunctor_map_signGen_ne
    (Λ : (idTwist (SingleObj Z2)).HalfFormFunctor ellSign lamQ) :
    Λ.toFunctor.map signGen ≠ 𝟙 _ := by
  intro h
  have hs : sgnZ2 (Multiplicative.ofAdd 1) = -1 := by decide
  have hv := Λ.map_vertical PUnit.unit (E := SingleObj.star Z2) (E' := SingleObj.star Z2)
    (show SingleObj.star Z2 ⟶ SingleObj.star Z2 from (Multiplicative.ofAdd 1 : Z2))
  change (Λ.toFunctor.map signGen).iso.hom ≫ (Λ.objIso signPt).hom.iso.hom =
    (Λ.objIso signPt).hom.iso.hom ≫ ((((Units.map (Int.castRingHom ℚ).toMonoidHom
      (sgnZ2 (Multiplicative.ofAdd 1)) : ℚˣ)) : ℚ) • 𝟙 (𝟙_ Q)) ▷ (𝟙_ Q) at hv
  rw [h, hs, MonoidalLinear.smul_whiskerRight, id_whiskerRight] at hv
  let φ : (Λ.toFunctor.obj signPt).root ≅ (𝟙_ Q ⊗ 𝟙_ Q : Q) := (Λ.objIso signPt).hom.iso
  have hv' : φ.hom = φ.hom ≫
      ((((Units.map (Int.castRingHom ℚ).toMonoidHom (-1 : ℤˣ) : ℚˣ)) : ℚ) • 𝟙 _) :=
    (Category.id_comp _).symm.trans hv
  have e0 : 𝟙 (𝟙_ Q ⊗ 𝟙_ Q : Q) =
      (((Units.map (Int.castRingHom ℚ).toMonoidHom (-1 : ℤˣ) : ℚˣ)) : ℚ) • 𝟙 _ := by
    have := congrArg (φ.inv ≫ ·) hv'
    simpa only [Iso.inv_hom_id, Iso.inv_hom_id_assoc] using this
  have e' : 𝟙 (𝟙_ Q) = (((Units.map (Int.castRingHom ℚ).toMonoidHom (-1 : ℤˣ) : ℚˣ)) : ℚ) •
      𝟙 (𝟙_ Q) := by
    have := congrArg (fun f => (λ_ (𝟙_ Q)).inv ≫ f ≫ (λ_ (𝟙_ Q)).hom) e0
    simpa only [Linear.smul_comp, Linear.comp_smul, Category.id_comp, Iso.inv_hom_id] using this
  have := congrArg (fun g => g.hom (1 : ℚ)) e'
  norm_num at this

section Form

variable {k g B : Type*} [CommRing k] [AddCommGroup g] [Module k g] [AddCommGroup B] [Module k B]

/-- `⟨x ⊗ b, y ⊗ b'⟩ = s(b ⊗ b')(x, y)`. -/
theorem ofTensorSquareRoot_tmul (s : TensorProduct k B B →ₗ[k] LinearMap.BilinForm k g)
    (x y : g) (b b' : B) :
    LinearMap.BilinForm.ofTensorSquareRoot s (x ⊗ₜ b) (y ⊗ₜ b') = s (b ⊗ₜ b') x y := by
  simp [LinearMap.BilinForm.ofTensorSquareRoot, TensorProduct.tensorTensorTensorComm_tmul,
    TensorProduct.map_tmul, TensorProduct.lift.tmul, TensorProduct.uncurry_apply]

/-- The form on `𝔤 ⊗ β^{1/2}` is symmetric when `s` is and takes symmetric values. -/
theorem isSymm_ofTensorSquareRoot (s : TensorProduct k B B →ₗ[k] LinearMap.BilinForm k g)
    (hs : ∀ b b', s (b ⊗ₜ b') = s (b' ⊗ₜ b)) (hsym : ∀ t, (s t).IsSymm) :
    (LinearMap.BilinForm.ofTensorSquareRoot s).IsSymm := by
  refine ⟨fun u v => ?_⟩
  induction u using TensorProduct.induction_on with
  | zero => simp
  | tmul x b =>
    induction v using TensorProduct.induction_on with
    | zero => simp
    | tmul y b' => rw [ofTensorSquareRoot_tmul, ofTensorSquareRoot_tmul, hs, (hsym _).eq]
    | add v w hv hw => simp only [map_add, LinearMap.add_apply, hv, hw]
  | add u u' hu hu' => simp only [map_add, LinearMap.add_apply, hu, hu']

end Form

/-- The split extension `N → N × G → G`. -/
def prodExt (N G : Type u) [CommGroup N] [CommGroup G] : GroupExtension N (N × G) G where
  inl := MonoidHom.inl N G
  rightHom := MonoidHom.snd N G
  inl_injective := fun _ _ h => congrArg Prod.fst h
  range_inl_eq_ker_rightHom := by
    ext ⟨n, g⟩
    constructor
    · rintro ⟨a, ha⟩; exact MonoidHom.mem_ker.2 (congrArg Prod.snd ha).symm
    · intro h; exact ⟨n, Prod.ext rfl (MonoidHom.mem_ker.1 h).symm⟩
  rightHom_surjective := fun g => ⟨(1, g), rfl⟩

/-- The unit splitting `g ↦ (1, g)`. -/
def unitSplitting (N G : Type u) [CommGroup N] [CommGroup G] : (prodExt N G).Splitting :=
  ⟨MonoidHom.inr N G, fun _ => rfl⟩

/-- The cyclic group of order `3`. -/
abbrev Z3 := Multiplicative (ZMod 3)

/-- `(χ • s)(g) = χ(g) s(g)`: `χ = id` moves the unit splitting to `g ↦ (g, g)`. -/
theorem smul_unitSplitting_apply :
    (MonoidHom.id Z3 • unitSplitting Z3 Z3) (Multiplicative.ofAdd 1) =
      (Multiplicative.ofAdd 1, Multiplicative.ofAdd 1) :=
  rfl

/-- `Hom(Z^∨, G_m)` acts freely on splittings. -/
theorem eq_one_of_smul_eq {N E G : Type u} [CommGroup N] [CommGroup E] [Group G]
    (S : GroupExtension N E G) (χ : G →* N) (s : S.Splitting) (h : χ • s = s) : χ = 1 :=
  MonoidHom.ext fun g => S.inl_injective <| by
    have e : S.inl (χ g) * s g = s g := DFunLike.congr_fun h g
    rw [MonoidHom.one_apply, map_one]
    exact mul_right_cancel (e.trans (one_mul _).symm)

/-- An element of the pullback `Γ ×_G E` lies over `δ` of its image in `Γ`. -/
theorem pullback_rightHom {N E G Γ : Type u} [CommGroup N] [CommGroup E] [Group G] [Group Γ]
    (S : GroupExtension N E G) (δ : Γ →* G) (x : (S.pullback δ).carrier) :
    δ ((S.pullback δ).ext.rightHom x) = S.rightHom (Subtype.val x : Γ × E).2 :=
  x.2

/-- Any two splittings differ by some `χ`: the action of `Hom(Z^∨, G_m)` is transitive. -/
theorem splittingMulAction_transitive {N E G : Type u} [CommGroup N] [CommGroup E] [Group G]
    (S : GroupExtension N E G) (s t : S.Splitting) : ∃ χ : G →* N, χ • s = t := by
  let d : G →* E := t.toMonoidHom / s.toMonoidHom
  have hd : ∀ g, d g ∈ S.inl.range := fun g => by
    rw [S.range_inl_eq_ker_rightHom, MonoidHom.mem_ker]
    show S.rightHom (t g / s g) = 1
    rw [map_div, t.rightHom_splitting, s.rightHom_splitting, div_self']
  let χ : G →* N :=
    (MonoidHom.ofInjective S.inl_injective).symm.toMonoidHom.comp (d.codRestrict _ hd)
  have hχ : ∀ g, S.inl (χ g) = d g := fun g =>
    congrArg Subtype.val ((MonoidHom.ofInjective S.inl_injective).apply_symm_apply ⟨d g, hd g⟩)
  refine ⟨χ, DFunLike.ext _ _ fun g => ?_⟩
  show S.inl (χ g) * s g = t g
  rw [hχ]
  exact div_mul_cancel (t g) (s g)

/-- (219): the splittings form a `Hom(Z^∨, G_m)`-torsor. -/
theorem splittingMulAction_torsor {N E G : Type u} [CommGroup N] [CommGroup E] [Group G]
    (S : GroupExtension N E G) (s t : S.Splitting) : ∃! χ : G →* N, χ • s = t := by
  obtain ⟨χ, hχ⟩ := splittingMulAction_transitive S s t
  refine ⟨χ, hχ, fun χ' hχ' => ?_⟩
  have h := eq_one_of_smul_eq S (χ⁻¹ * χ') s (by rw [mul_smul, hχ', ← hχ, ← mul_smul,
    inv_mul_cancel, one_smul])
  exact (inv_mul_eq_one.mp h).symm

/-- Degenerate case: the pullback along `δ = 1` is split. -/
theorem pullback_one_split {N E G Γ : Type u} [CommGroup N] [CommGroup E] [Group G] [Group Γ]
    (S : GroupExtension N E G) : Nonempty (S.pullback (1 : Γ →* G)).ext.Splitting :=
  ⟨⟨((MonoidHom.id Γ).prod 1).codRestrict _ fun γ =>
    show (1 : Γ →* G) γ = S.rightHom 1 by rw [MonoidHom.one_apply, map_one], fun _ => rfl⟩⟩

/-- The cyclic group of order `4`. -/
abbrev Z4 := Multiplicative (ZMod 4)

/-- The non-split extension `Z/2 → Z/4 → Z/2`, `1 ↦ 2`. -/
def z4Ext : GroupExtension Z2 Z4 Z2 where
  inl := { toFun := fun x => Multiplicative.ofAdd (2 * ((Multiplicative.toAdd x).val : ZMod 4))
           map_one' := by decide
           map_mul' := by decide }
  rightHom := { toFun := fun x => Multiplicative.ofAdd ((Multiplicative.toAdd x).val : ZMod 2)
                map_one' := by decide
                map_mul' := by decide }
  inl_injective := by decide
  range_inl_eq_ker_rightHom := by
    ext x
    simp only [MonoidHom.mem_range, MonoidHom.mem_ker, MonoidHom.coe_mk, OneHom.coe_mk]
    revert x
    decide
  rightHom_surjective := by decide

/-- The pullback of `Z/4 → Z/2` along `δ = id`: `inl 1 = (1, 2)`. -/
theorem pullback_z4Ext_inl :
    (((z4Ext.pullback (MonoidHom.id Z2)).ext.inl (Multiplicative.ofAdd 1)).1 : Z2 × Z4) =
      (1, Multiplicative.ofAdd 2) :=
  rfl

/-- The pullback of `Z/4 → Z/2` along `δ = id`: `(1, 1) ↦ 1`. -/
theorem pullback_z4Ext_rightHom :
    (z4Ext.pullback (MonoidHom.id Z2)).ext.rightHom
      ⟨(Multiplicative.ofAdd 1, Multiplicative.ofAdd 1), rfl⟩ = Multiplicative.ofAdd 1 :=
  rfl

/-- The pullback of `Z/4 → Z/2` along `δ = id` is not split. -/
theorem pullback_z4Ext_not_split :
    IsEmpty (z4Ext.pullback (MonoidHom.id Z2)).ext.Splitting := by
  refine ⟨fun s => ?_⟩
  have h1 : (s (Multiplicative.ofAdd 1)).1.1 = Multiplicative.ofAdd 1 :=
    s.rightHom_splitting (Multiplicative.ofAdd 1)
  have h2 : z4Ext.rightHom (s (Multiplicative.ofAdd 1)).1.2 = Multiplicative.ofAdd 1 :=
    (s (Multiplicative.ofAdd 1)).2.symm.trans h1
  have h3 : (s (Multiplicative.ofAdd 1)).1.2 * (s (Multiplicative.ofAdd 1)).1.2 = 1 := by
    have := congrArg (fun x : (z4Ext.pullback (MonoidHom.id Z2)).carrier => x.1.2)
      ((map_mul s.toMonoidHom (Multiplicative.ofAdd 1) (Multiplicative.ofAdd 1)).symm.trans
        ((congrArg s.toMonoidHom (by decide)).trans (map_one s.toMonoidHom)))
    exact this
  revert h2 h3
  generalize (s (Multiplicative.ofAdd 1)).1.2 = z
  revert z
  decide

section Torsor

variable {N G : Type u} [CommGroup N] [CommGroup G] {T : Type u} [MulAction (G →* N) T]
  [Nonempty T] (hT : ∀ t t' : T, ∃! χ : G →* N, χ • t = t')

/-- The splitting `g ↦ [t, (1, g)]` of `(219)⁻¹(T)` attached to `t ∈ T`. -/
noncomputable def torsorSplitting (t : T) : (GroupExtension.ofTorsor hT).Splitting :=
  ⟨(GroupExtension.contractedProductMk hT t).comp (MonoidHom.inr N G), fun _ => rfl⟩

/-- `t ↦ [t, (1, -)]` is `Hom(G, N)`-equivariant. -/
theorem torsorSplitting_smul (χ : G →* N) (t : T) :
    torsorSplitting hT (χ • t) = χ • torsorSplitting hT t := by
  refine DFunLike.ext _ _ fun g => Subtype.ext (funext fun t' => ?_)
  have e : (hT (χ • t) t').exists.choose = (hT t t').exists.choose * χ⁻¹ :=
    (hT (χ • t) t').unique (hT (χ • t) t').exists.choose_spec
      (by rw [mul_smul, inv_smul_smul, (hT t t').exists.choose_spec])
  show GroupExtension.homTwist N G (hT (χ • t) t').exists.choose⁻¹ (1, g) =
    (χ g, 1) * GroupExtension.homTwist N G (hT t t').exists.choose⁻¹ (1, g)
  rw [e]
  refine Prod.ext ?_ (one_mul g).symm
  simp only [GroupExtension.homTwist, MonoidHom.prod_apply, MonoidHom.mul_apply,
    MonoidHom.coe_fst, MonoidHom.coe_snd, MonoidHom.coe_comp, Function.comp_apply,
    MonoidHom.inv_apply, Prod.fst_mul, one_mul, mul_inv, inv_inv]
  exact mul_comm _ _

/-- Splittings of `(219)⁻¹(T)` recover `T`: `t ↦ [t, (1, -)]` is bijective (and equivariant). -/
theorem torsorSplitting_bijective : Function.Bijective (torsorSplitting hT) := by
  refine ⟨fun t t' h => ?_, fun s => ?_⟩
  · obtain ⟨χ, hχ, -⟩ := hT t t'
    have h1 : χ = 1 := eq_one_of_smul_eq _ χ (torsorSplitting hT t)
      (by rw [← torsorSplitting_smul, hχ, h])
    rw [← hχ, h1, one_smul]
  · obtain ⟨χ, hχ⟩ :=
      splittingMulAction_transitive _ (torsorSplitting hT (Classical.arbitrary T)) s
    exact ⟨χ • Classical.arbitrary T, by rw [torsorSplitting_smul, hχ]⟩

end Torsor

/-- `(o, a) • g = g a⁻¹` for `G(O_S) = 1`, `G(A_S) = G(K_S) = Z/3`. -/
abbrev uact : MulAction (PUnit.{1} × Z3) Z3 :=
  AlgebraicGeometry.uniformizationAction 1 (MonoidHom.id Z3)

/-- (161) with `φ`, `ψ`, `ρ` the identity of `Z/3`. -/
abbrev classMap :=
  AlgebraicGeometry.bunGToCoboundaryQuotient (1 : PUnit.{1} →* Z3) (MonoidHom.id Z3)
    (MonoidHom.id Z3) (MonoidHom.id Z3) (MonoidHom.id Z3) (fun _ => rfl) (fun _ => rfl)

/-- (161) sends the bundle `g` to its class `φ(g)`. -/
theorem classMap_obj (g : Z3) :
    classMap.obj (@ActionCategory.objEquiv _ _ _ uact g) =
      @ActionCategory.objEquiv Z3 _ Z3 (MulAction.compHom Z3 (MonoidHom.id Z3)) g :=
  rfl

/-- (161) sends the isomorphism `a : g → g a⁻¹` to `ψ(a)⁻¹`. -/
theorem classMap_map (g a : Z3) :
    (classMap.map (X := @ActionCategory.objEquiv _ _ _ uact g)
      (Y := @ActionCategory.objEquiv _ _ _ uact (g * a⁻¹))
      ⟨((), a), show (1 : Z3) * g * a⁻¹ = g * a⁻¹ by rw [one_mul]⟩).1 = a⁻¹ :=
  rfl

/-- The regular `A`-set is an `A`-torsor. -/
theorem isTorsor_regular (A : Type u) [Group A] : (Action.ofMulAction A A).IsTorsor :=
  ⟨⟨(1 : A)⟩, fun (x y : A) => ⟨y * x⁻¹,
    by simp only [Action.ofMulAction_apply, smul_eq_mul, inv_mul_cancel_right]; rfl, fun a ha => by
    simp only [Action.ofMulAction_apply, smul_eq_mul] at ha
    rw [← ha, mul_inv_cancel_right]⟩⟩

/-- The empty `A`-set is not a torsor. -/
theorem not_isTorsor_empty (A : Type u) [Group A] :
    ¬ ({ V := PEmpty.{u + 1}, ρ := 1 } : Action (Type u) A).IsTorsor :=
  fun ⟨⟨x⟩, _⟩ => x.elim

/-- A point with trivial action of a nontrivial group is not a torsor. -/
theorem not_isTorsor_point (A : Type u) [Group A] [Nontrivial A] :
    ¬ ({ V := PUnit.{u + 1}, ρ := 1 } : Action (Type u) A).IsTorsor := by
  rintro ⟨-, h⟩
  obtain ⟨a, ha⟩ := exists_ne (1 : A)
  obtain ⟨b, -, hb⟩ := h PUnit.unit PUnit.unit
  exact ha ((hb a rfl).trans (hb 1 rfl).symm)

/-- The trivial `μ∞`-torsor with the trivial lift is an `ℓ_S E`. -/
theorem nonempty_arcEquivariantTorsor (k : Type u) [Field k] (H : Type u) [CommRing H]
    [HopfAlgebra k H] (S : Type u) [Nonempty S] [Finite S]
    (C : AlgebraicGeometry.PuncturedCurve k S)
    (R : Type u) [CommRing R] [Algebra k R] :
    Nonempty (AlgebraicGeometry.ArcEquivariantTorsor k H S C R) :=
  ⟨⟨(Functor.const _).obj (Action.ofMulAction _ _), fun _ => isTorsor_regular _⟩⟩

/-- Every `ℓ_S E` has non-empty fibres. -/
theorem ArcEquivariantTorsor.nonempty_fibre {k : Type u} [Field k] {H : Type u} [CommRing H]
    [HopfAlgebra k H] {S : Type u} [Nonempty S] [Finite S]
    {C : AlgebraicGeometry.PuncturedCurve k S}
    {R : Type u} [CommRing R] [Algebra k R] (T : AlgebraicGeometry.ArcEquivariantTorsor k H S C R)
    (x) : Nonempty (T.toFunctor.obj x).V :=
  (T.isTorsor x).1

/-- `τ_E` on `Π^S/H¹ = 1/(Z/3)`: the regular `Z/3`-torsor, `h` acting by right translation by
`h^k` (trivial at `k = 0`). -/
def tauZ3 (k : ℕ) :
    @ActionCategory Z3 _ PUnit.{1} (MulAction.compHom PUnit.{1} (1 : Z3 →* PUnit.{1})) ⥤
      Action (Type) Z3 :=
  letI := MulAction.compHom PUnit.{1} (1 : Z3 →* PUnit.{1})
  { obj _ := Action.ofMulAction Z3 Z3
    map f := ⟨↾fun a : Z3 => a * (show Z3 from f.1) ^ k, fun g => by
      ext a
      exact mul_assoc (g : Z3) a _⟩
    map_id x := by
      ext a
      revert a
      show ∀ a : Z3, a * (show Z3 from (𝟙 x : x ⟶ x).1) ^ k = a
      intro a
      rw [ActionCategory.id_val, one_pow, mul_one]
    map_comp {x y z} f g := by
      ext a
      revert a
      show ∀ a : Z3, a * (show Z3 from (f ≫ g).1) ^ k =
        a * (show Z3 from f.1) ^ k * (show Z3 from g.1) ^ k
      intro a
      rw [ActionCategory.comp_val, mul_pow, mul_comm ((show Z3 from g.1) ^ k), mul_assoc] }

/-- `ℓ_S E` for `G(O_S) = G(K_S) = G(A_S) = Z/3`, `Π^S = 1`, `ψ = id`, `τ_E = tauZ3 k`. -/
noncomputable abbrev ellZ3 (k : ℕ) :=
  AlgebraicGeometry.coboundaryPullback (MonoidHom.id Z3) ⊤ (1 : Z3 →* PUnit.{1})
    (⊤ : Subgroup Z3).subtype (1 : Z3 →* PUnit.{1}) (fun _ => rfl) (fun _ => rfl) (tauZ3 k)

/-- The one point of `G(K_S)/G(A_S) = (Z/3)/(Z/3)`. -/
abbrev ptZ3 := @ActionCategory.objEquiv Z3 _ (Z3 ⧸ (⊤ : Subgroup Z3))
  (MulAction.compHom _ (MonoidHom.id Z3)) (QuotientGroup.mk 1)

/-- The arrow `o : x → o • x = x` of the `G(O_S)`-groupoid. -/
abbrev arrowZ3 (o : Z3) : ptZ3 ⟶ ptZ3 :=
  ⟨o, @Subsingleton.elim _ QuotientGroup.subsingleton_quotient_top _ _⟩

/-- The action of `o ∈ G(O_S)` on the fibre `Z/3` of `ℓ_S E` at the point. -/
noncomputable def monodromyZ3 (k : ℕ) (o : Z3) : Z3 → Z3 :=
  fun a => ((ellZ3 k).map (arrowZ3 o)).hom a

/-- At `τ_E` nontrivial, `o ∈ G(O_S)` acts on `ℓ_S E` by `ψ(a)⁻¹ = o⁻¹`: nontrivial monodromy
through `ψ`. -/
theorem ellZ3_map_one (o : Z3) : monodromyZ3 1 o 1 = o⁻¹ := by
  unfold monodromyZ3 ellZ3 AlgebraicGeometry.coboundaryPullback
  rw [Functor.comp_map, Functor.comp_map]
  unfold tauZ3 AlgebraicGeometry.bunGToCoboundaryQuotient AlgebraicGeometry.uniformizationQuotient
  change (1 : Z3) * ((Quotient.out ptZ3.back)⁻¹ * (o * Quotient.out ptZ3.back))⁻¹ ^ 1 = o⁻¹
  rw [mul_comm o, ← mul_assoc, inv_mul_cancel, one_mul, pow_one, one_mul]

/-- At `τ_E` nontrivial the lift is nontrivial. -/
theorem ellZ3_map_ne : monodromyZ3 1 (Multiplicative.ofAdd 1) 1 ≠ 1 := by
  rw [ellZ3_map_one]
  decide

/-- At `τ_E` trivial, `G(O_S)` acts trivially on `ℓ_S E`. -/
theorem ellZ3_map_zero (o a : Z3) : monodromyZ3 0 o a = a := by
  unfold monodromyZ3 ellZ3 AlgebraicGeometry.coboundaryPullback
  rw [Functor.comp_map, Functor.comp_map]
  unfold tauZ3 AlgebraicGeometry.bunGToCoboundaryQuotient AlgebraicGeometry.uniformizationQuotient
  change a * ((Quotient.out ptZ3.back)⁻¹ * (o * Quotient.out ptZ3.back))⁻¹ ^ 0 = a
  rw [pow_zero, mul_one]

/-- The trivial central extension `N × Γ` of `Γ` by `N`. -/
def prodCentral (N Γ : Type) [CommGroup N] [CommGroup Γ] : CentralGroupExtension N Γ where
  carrier := N × Γ
  ext := prodExt N Γ
  inl_mem_center _ := Subgroup.mem_center_iff.2 fun _ => mul_comm _ _

/-- `N × Γ` acts on `Γ` through `Γ`. -/
instance prodCentralMulAction : MulAction (prodCentral (ZMod 3)ˣ Z2).carrier Z2 :=
  MulAction.compHom Z2 (MonoidHom.snd (ZMod 3)ˣ Z2)

/-- The trivial line with `(c, γ)` acting by `c`. -/
def linearizationModel : (prodCentral (ZMod 3)ˣ Z2).Linearization Z2 where
  toFunctor :=
    { obj := fun _ => ModuleCat.of (ZMod 3) (ZMod 3)
      map := fun f => (((f.1 : (ZMod 3)ˣ × Z2).1 : (ZMod 3)ˣ) : ZMod 3) • 𝟙 _
      map_id := fun _ => show (((1 : (ZMod 3)ˣ) : ZMod 3)) • 𝟙 _ = 𝟙 _ by
        rw [Units.val_one, one_smul]
      map_comp := fun f g => by
        obtain ⟨⟨c, γ⟩, hf⟩ := f; obtain ⟨⟨c', γ'⟩, hg⟩ := g
        show ((c' * c : (ZMod 3)ˣ) : ZMod 3) • 𝟙 _ =
          ((c : ZMod 3) • 𝟙 _) ≫ ((c' : ZMod 3) • 𝟙 _)
        rw [Units.val_mul, Linear.smul_comp, Linear.comp_smul, Category.id_comp, smul_smul,
          mul_comm] }
  invertible := fun _ => show Module.Invertible (ZMod 3) (ZMod 3) from inferInstance
  inl_smul := fun _ y => one_mul y
  map_inl := fun _ _ => rfl

/-- The trivial line with `(c, γ)` acting by `c` is a linearization. -/
theorem nonempty_linearization : Nonempty ((prodCentral (ZMod 3)ˣ Z2).Linearization Z2) :=
  ⟨linearizationModel⟩

/-- `q^*` from a point: the constant family on `Y = Z/2`. -/
abbrev constPullback : ModuleCat.{0} (ZMod 3) ⥤ (Discrete Z2 ⥤ ModuleCat.{0} (ZMod 3)) :=
  Functor.const (Discrete Z2)

/-- `λ_L^∧` with `λ⁰_L` the trivial line: the model above, its line `q^*λ⁰_L`. -/
def halfFormLinearizationModel : (prodCentral (ZMod 3)ˣ Z2).HalfFormLinearization Z2
    constPullback (ModuleCat.of (ZMod 3) (ZMod 3)) where
  toLinearization := linearizationModel
  lineIso := Discrete.natIso fun _ => Iso.refl _

/-- An invertible module over `Z/3` has a nonzero vector. -/
theorem exists_ne_zero_of_invertible (M : ModuleCat.{0} (ZMod 3))
    [Module.Invertible (ZMod 3) M] : ∃ v : M, v ≠ 0 := by
  by_contra! key
  have h0 : ∀ t, contractLeft (ZMod 3) M t = 0 := fun t => by
    induction t using TensorProduct.induction_on with
    | zero => exact map_zero _
    | tmul f m => rw [contractLeft_apply, key m, map_zero]
    | add a b ha hb => rw [map_add, ha, hb, add_zero]
  obtain ⟨t, ht⟩ := (Module.Invertible.bijective (R := ZMod 3) (M := M)).2 1
  exact one_ne_zero (ht.symm.trans (h0 t))

/-- The tie to `λ⁰_L` bites: no `λ_L^∧` has line `q^*0`. -/
theorem isEmpty_halfFormLinearization_zero :
    IsEmpty ((prodCentral (ZMod 3)ˣ Z2).HalfFormLinearization Z2 constPullback
      (ModuleCat.of (ZMod 3) PUnit.{1})) := by
  refine ⟨fun Λ => ?_⟩
  let y := ActionCategory.objEquiv (prodCentral (ZMod 3)ˣ Z2).carrier Z2 1
  have := Λ.invertible y
  obtain ⟨v, hv⟩ := exists_ne_zero_of_invertible (Λ.toFunctor.obj y)
  have e := Λ.lineIso.app ⟨1⟩
  exact hv (by
    rw [← e.hom_inv_id_apply v]
    exact (congrArg e.inv.hom (show e.hom.hom v = 0 from rfl)).trans (map_zero _))

/-- The sign `Z/2 → (Z/3)ˣ`. -/
abbrev sgnZ3 : Z2 →* (ZMod 3)ˣ := (Units.map (Int.castRingHom (ZMod 3)).toMonoidHom).comp sgnZ2

/-- The character `(c, γ) ↦ c · sign(γ)` of `(Z/3)ˣ × Z/2`. -/
def signChar : (prodCentral (ZMod 3)ˣ Z2).carrier →* (ZMod 3)ˣ :=
  MonoidHom.fst (ZMod 3)ˣ Z2 * sgnZ3.comp (MonoidHom.snd (ZMod 3)ˣ Z2)

/-- The character is `c` on the centre. -/
theorem signChar_inl (c : (ZMod 3)ˣ) : signChar ((prodCentral (ZMod 3)ˣ Z2).ext.inl c) = c := by
  show c * sgnZ3 1 = c
  rw [map_one, mul_one]

/-- The trivial line with `(c, γ)` acting by `c · sign(γ)`: `Γ = Z/2` acts non-trivially. -/
def signLinearization : (prodCentral (ZMod 3)ˣ Z2).Linearization Z2 where
  toFunctor :=
    { obj := fun _ => ModuleCat.of (ZMod 3) (ZMod 3)
      map := fun f => ((signChar f.1 : (ZMod 3)ˣ) : ZMod 3) • 𝟙 _
      map_id := fun _ => show ((signChar 1 : (ZMod 3)ˣ) : ZMod 3) • 𝟙 _ = 𝟙 _ by
        rw [map_one, Units.val_one, one_smul]
      map_comp := fun f g => by
        obtain ⟨a, hf⟩ := f; obtain ⟨b, hg⟩ := g
        change (prodCentral (ZMod 3)ˣ Z2).carrier at a b
        show ((signChar (b * a) : (ZMod 3)ˣ) : ZMod 3) • 𝟙 _ =
          (((signChar a : (ZMod 3)ˣ) : ZMod 3) • 𝟙 _) ≫
            (((signChar b : (ZMod 3)ˣ) : ZMod 3) • 𝟙 _)
        rw [map_mul, Units.val_mul, Linear.smul_comp, Linear.comp_smul, Category.id_comp,
          smul_smul, mul_comm] }
  invertible := fun _ => show Module.Invertible (ZMod 3) (ZMod 3) from inferInstance
  inl_smul := fun _ y => one_mul y
  map_inl := fun c _ => congrArg (fun u : (ZMod 3)ˣ => (u : ZMod 3) • 𝟙 _) (signChar_inl c)

/-- `q^* = 𝟭` on families over `Y = Z/2` (not a pullback from a point). -/
abbrev idPullback :
    (Discrete Z2 ⥤ ModuleCat.{0} (ZMod 3)) ⥤ (Discrete Z2 ⥤ ModuleCat.{0} (ZMod 3)) :=
  𝟭 _

/-- `λ⁰_L`: the family of trivial lines on `Y = Z/2`. -/
abbrev lineFamily : Discrete Z2 ⥤ ModuleCat.{0} (ZMod 3) :=
  Discrete.functor fun _ => ModuleCat.of (ZMod 3) (ZMod 3)

/-- `λ_L^∧` over `q^* = 𝟭`, `Γ = Z/2` acting by signs, the identification with `q^*λ⁰_L` being
multiplication by `sign(y)` at `y ∈ Y`. -/
def signHalfFormLinearization : (prodCentral (ZMod 3)ˣ Z2).HalfFormLinearization Z2
    idPullback lineFamily where
  toLinearization := signLinearization
  lineIso := Discrete.natIso fun y =>
    show ModuleCat.of (ZMod 3) (ZMod 3) ≅ ModuleCat.of (ZMod 3) (ZMod 3) from
      (LinearEquiv.smulOfUnit (sgnZ3 y.as)).toModuleIso

/-- The centre `G_m ⊂ G(K)^` never acts trivially: over `Z/3`, `-1` acts by `-1 ≠ 1`. -/
theorem map_inl_neg_one_ne {Γ Y : Type} [Group Γ] (Ê : CentralGroupExtension (ZMod 3)ˣ Γ)
    [MulAction Ê.carrier Y] (Λ : Ê.Linearization Y) (y : Y) :
    Λ.toFunctor.map (⟨Ê.ext.inl (-1), Λ.inl_smul (-1) y⟩ :
      ActionCategory.objEquiv _ Y y ⟶ ActionCategory.objEquiv _ Y y) ≠ 𝟙 _ := by
  intro h
  have h' := (Λ.map_inl (-1) y).symm.trans h
  have key : ∀ v : Λ.toFunctor.obj (ActionCategory.objEquiv _ Y y), v = 0 := fun v => by
    have hv : ((-1 : (ZMod 3)ˣ) : ZMod 3) • v = v := congrArg (fun f => ModuleCat.Hom.hom f v) h'
    rw [Units.val_neg, Units.val_one] at hv
    calc v = ((-1 : ZMod 3) - 1) • v := by rw [show (-1 : ZMod 3) - 1 = 1 by decide, one_smul]
      _ = 0 := by rw [sub_smul, hv, one_smul, sub_self]
  have h0 : ∀ t, contractLeft (ZMod 3) (Λ.toFunctor.obj (ActionCategory.objEquiv _ Y y)) t = 0 :=
    fun t => by
      induction t using TensorProduct.induction_on with
      | zero => exact map_zero _
      | tmul f m => rw [contractLeft_apply, key m, map_zero]
      | add a b ha hb => rw [map_add, ha, hb, add_zero]
  obtain ⟨t, ht⟩ := (Λ.invertible (ActionCategory.objEquiv _ Y y)).bijective.2 1
  exact one_ne_zero (ht.symm.trans (h0 t))

end HalfFormSanity
