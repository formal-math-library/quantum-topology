import Canon.RepresentationTheory.GeometricLanglands.Vanishing.JacobianLocalSystem
import Canon.RepresentationTheory.GeometricLanglands.Vanishing.Eigensheaf.Sanity
import Canon.AlgebraicGeometry.Perverse.LocalFourier.Sanity

noncomputable section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits
open CategoryTheory.ShriekSheafFormalism

namespace Representation

/-- The standard representation of `GL_n(k)` on `kⁿ`. -/
def stdRep (k : Type*) [Field k] (n : ℕ) : Representation k (GL (Fin n) k) (Fin n → k) :=
  (Units.coeHom _).comp Matrix.GeneralLinearGroup.toLin.toMonoidHom

/-- `g ∈ GL_n(k)` acts on `kⁿ` by `v ↦ g · v`. -/
theorem stdRep_apply (k : Type*) [Field k] (n : ℕ) (g : GL (Fin n) k) (v : Fin n → k) :
    stdRep k n g v = Matrix.mulVec (g : Matrix (Fin n) (Fin n) k) v :=
  rfl

variable {X : Type*} [TopologicalSpace X] {x₀ : X} {k : Type*} [Field k]

/-- The local system associated to `E` and the standard representation of `GL_n` is `E`: a loop
`γ` acts on `kⁿ` by the matrix `E(γ)`, not trivially and not by its inverse transpose.
Catalogue: rt-con-local-system-e-sheaf-e. -/
theorem associatedLocalSystem_stdRep {n : ℕ} (E : FundamentalGroup X x₀ →* GL (Fin n) k)
    (γ : FundamentalGroup X x₀) (v : Fin n → k) :
    associatedLocalSystem (stdRep k n) E γ v = Matrix.mulVec (E γ : Matrix (Fin n) (Fin n) k) v :=
  stdRep_apply k n (E γ) v

/-- Change of structure group: the local system associated to `ρ ∘ φ` and `E` is the one
associated to `ρ` and the pushed-out local system `φ ∘ E`.
Catalogue: rt-con-local-system-e-sheaf-e. -/
theorem associatedLocalSystem_comp {m n : ℕ} {V : Type*} [AddCommGroup V] [Module k V]
    (ρ : Representation k (GL (Fin n) k) V) (φ : GL (Fin m) k →* GL (Fin n) k)
    (E : FundamentalGroup X x₀ →* GL (Fin m) k) :
    associatedLocalSystem (ρ.comp φ) E = associatedLocalSystem ρ (φ.comp E) :=
  rfl

/-- For any group `Γ` (the étale `π₁` of FGV's `ℓ`-adic setting, a topological `π₁`, …), a
nontrivial local system `E : Γ →* GL_n(k)` gives a nontrivial `E_std`: the associated local
system is not the trivial one.
Catalogue: rt-con-local-system-e-sheaf-e. -/
theorem associatedLocalSystem_stdRep_ne_trivial {Γ : Type*} [Group Γ] {n : ℕ}
    (E : Γ →* GL (Fin n) k) (hE : E ≠ 1) :
    associatedLocalSystem (stdRep k n) E ≠ Representation.trivial k Γ (Fin n → k) := by
  intro h
  apply hE
  refine MonoidHom.ext fun γ => Units.ext (Matrix.toLin'.injective (LinearMap.ext fun v => ?_))
  have hv : Matrix.mulVec ((E γ : GL (Fin n) k) : Matrix (Fin n) (Fin n) k) v = v :=
    LinearMap.congr_fun (DFunLike.congr_fun h γ) v
  simp only [Matrix.toLin'_apply, hv, MonoidHom.one_apply, Units.val_one, Matrix.toLin'_one,
    LinearMap.id_coe, id_eq]

/-- The trivial local system `E = 1` gives the trivial `E_ρ`, for every representation `ρ` of
`GL_n(k)` and every group `Γ`.
Catalogue: rt-con-local-system-e-sheaf-e. -/
theorem associatedLocalSystem_one {Γ : Type*} [Group Γ] {n : ℕ} {V : Type*} [AddCommGroup V]
    [Module k V] (ρ : Representation k (GL (Fin n) k) V) :
    associatedLocalSystem ρ (1 : Γ →* GL (Fin n) k) = Representation.trivial k Γ V :=
  MonoidHom.comp_one ρ

end Representation

namespace FundamentalGroup

variable {X : Type*} [TopologicalSpace X] {x₀ : X} {k : Type*} [Field k]
variable {J : Type*} [TopologicalSpace J] {j₀ : J}

/-- `E_Jac` pulled back along `π₁(X)^ab ≅ π₁(Jac)` is `χ`: on the class of a loop `γ` of `X`,
`E_Jac(ι[γ]) = χ(γ)` (and not `χ(γ)⁻¹`).
Catalogue: rt-con-local-system-e-jac-jacobian-associated-rank-one-local-system. -/
theorem jacobianLocalSystem_apply_of (χ : FundamentalGroup X x₀ →* kˣ)
    (ι : Abelianization (FundamentalGroup X x₀) ≃* FundamentalGroup J j₀)
    (γ : FundamentalGroup X x₀) :
    jacobianLocalSystem χ ι (ι (Abelianization.of γ)) = χ γ := by
  simp only [jacobianLocalSystem, MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_comp,
    MonoidHom.coe_coe, Function.comp_apply, MulEquiv.symm_apply_apply, Abelianization.lift_apply_of]

/-- `E_Jac ∘ ι` is the factorisation `Abelianization.lift χ` of `χ` through `π₁(X)^ab`.
Catalogue: rt-con-local-system-e-jac-jacobian-associated-rank-one-local-system. -/
theorem jacobianLocalSystem_comp_iota (χ : FundamentalGroup X x₀ →* kˣ)
    (ι : Abelianization (FundamentalGroup X x₀) ≃* FundamentalGroup J j₀) :
    (jacobianLocalSystem χ ι).comp ι.toMonoidHom = Abelianization.lift χ :=
  MonoidHom.ext fun a => by
    simp only [jacobianLocalSystem, MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_comp,
      MonoidHom.coe_coe, Function.comp_apply, MulEquiv.symm_apply_apply]

/-- `E_Jac` is the only rank-one local system on `Jac` whose value on `ι[γ]` is `χ(γ)` for every
loop `γ` of `X`.
Catalogue: rt-con-local-system-e-jac-jacobian-associated-rank-one-local-system. -/
theorem jacobianLocalSystem_unique (χ : FundamentalGroup X x₀ →* kˣ)
    (ι : Abelianization (FundamentalGroup X x₀) ≃* FundamentalGroup J j₀)
    (ψ : FundamentalGroup J j₀ →* kˣ) (hψ : ∀ γ, ψ (ι (Abelianization.of γ)) = χ γ) :
    ψ = jacobianLocalSystem χ ι := by
  have h : ψ.comp ι.toMonoidHom = (jacobianLocalSystem χ ι).comp ι.toMonoidHom :=
    Abelianization.hom_ext _ _ (MonoidHom.ext fun γ => by
      simp only [MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_comp, MonoidHom.coe_coe,
        Function.comp_apply, hψ, jacobianLocalSystem, MulEquiv.symm_apply_apply,
        Abelianization.lift_apply_of])
  refine MonoidHom.ext fun y => ?_
  simpa only [MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_comp, MonoidHom.coe_coe,
    Function.comp_apply, MulEquiv.apply_symm_apply] using DFunLike.congr_fun h (ι.symm y)

/-- Genus `0`: if `π₁(Jac, 0)` is trivial (`Jac` a point), then `E_Jac` is the trivial rank-one
local system, whatever `χ` is.
Catalogue: rt-con-local-system-e-jac-jacobian-associated-rank-one-local-system. -/
theorem jacobianLocalSystem_eq_one_of_subsingleton [Subsingleton (FundamentalGroup J j₀)]
    (χ : FundamentalGroup X x₀ →* kˣ)
    (ι : Abelianization (FundamentalGroup X x₀) ≃* FundamentalGroup J j₀) :
    jacobianLocalSystem χ ι = 1 :=
  MonoidHom.ext fun y => by rw [Subsingleton.elim y 1, map_one, MonoidHom.one_apply]

end FundamentalGroup

namespace AlgebraicGeometry.Laumon

/-- `X^µ = {(x₁, x₂) | x₁ ≠ x₂} ⊂ X × X` for `X = Fin 2` (two distinct weights of
multiplicity one). -/
abbrev OffDiag : Type := {p : Fin 2 × Fin 2 // p.1 ≠ p.2}

/-- `(E_{µ_1})^{(1)}` on `X = Fin 2`, degree `1`, constant trace `2`. -/
def sheafOne : model.D (Fin 2) := ⟨(Multiplicative.ofAdd 1, fun _ => 2)⟩

/-- `(E_{µ_2})^{(1)}` on `X = Fin 2`, degree `1`, trace `3` at `0` and `5` at `1`. -/
def sheafTwo : model.D (Fin 2) := ⟨(Multiplicative.ofAdd 1, fun x => if x = 0 then 3 else 5)⟩

/-- The dominant weight `(1, 0)` of `GL_2`. -/
def wt10 : {lam : Fin 2 → ℕ // Antitone lam} :=
  ⟨![1, 0], by unfold Antitone; decide⟩

/-- The empty dominant weight of `GL_0`. -/
def wt0 : {lam : Fin 0 → ℕ // Antitone lam} :=
  ⟨finZeroElim, by intro a; exact a.elim0⟩

instance : Nonempty {lam : Fin 0 → ℕ // Antitone lam} := ⟨wt0⟩

/-- In the model, `E_µ` on `X^µ ⊂ X × X` is `S_1 ⊠ S_2` restricted off the diagonal: degree
`1 + 1 = 2` and trace `(x₁, x₂) ↦ 2 · S_2(x₂)`, both factors present.
Catalogue: rt-con-local-system-e-sheaf-e. -/
theorem diagonalComplementSheaf_model :
    diagonalComplementSheaf model (Y := fun _ => Fin 2)
        (![fst (Fin 2) (Fin 2), snd (Fin 2) (Fin 2)] : Fin 2 → (Fin 2 ⊗ Fin 2 ⟶ Fin 2))
        (↾fun p : OffDiag => p.1) ![sheafOne, sheafTwo] =
      (⟨(Multiplicative.ofAdd 2, fun p => 2 * if p.1.2 = 0 then 3 else 5)⟩ : model.D OffDiag) := by
  refine Discrete.ext (Prod.ext ?_ (funext fun p => ?_))
  · show Multiplicative.ofAdd (1 : ℤ) * (Multiplicative.ofAdd 1 * 1) = Multiplicative.ofAdd 2
    rfl
  · show (2 : ℚ) * ((if p.1.2 = 0 then 3 else 5) * 1) = 2 * if p.1.2 = 0 then 3 else 5
    rw [mul_one]

/-- In the model, `'E_µ` on `Q^µ = X^µ × Fin 3` depends only on the marked points: its trace at
`(x, e)` is that of `E_µ` at `x`, in degree `2` (no shift is added).
Catalogue: rt-con-local-system-e-sheaf-e. -/
theorem markedPointSheaf_model :
    markedPointSheaf model (Y := fun _ => Fin 2)
        (![fst (Fin 2) (Fin 2), snd (Fin 2) (Fin 2)] : Fin 2 → (Fin 2 ⊗ Fin 2 ⟶ Fin 2))
        (↾fun p : OffDiag => p.1) (↾fun q : OffDiag × Fin 3 => q.1) ![sheafOne, sheafTwo] =
      (⟨(Multiplicative.ofAdd 2, fun q => 2 * if q.1.1.2 = 0 then 3 else 5)⟩ :
        model.D (OffDiag × Fin 3)) := by
  refine Discrete.ext (Prod.ext ?_ (funext fun q => ?_))
  · show Multiplicative.ofAdd (1 : ℤ) * (Multiplicative.ofAdd 1 * 1) = Multiplicative.ofAdd 2
    rfl
  · show (2 : ℚ) * ((if q.1.1.2 = 0 then 3 else 5) * 1) = 2 * if q.1.1.2 = 0 then 3 else 5
    rw [mul_one]

/-- With no marked points (`s = 0`), in every formalism `'E_µ ≅ ℚ_ℓ`: the empty external product
is the unit and pull-backs preserve it.
Catalogue: rt-con-local-system-e-sheaf-e. -/
theorem markedPointSheaf_zero_iso {C : Type*} [Category C] [CartesianMonoidalCategory C]
    (F : ShriekSheafFormalism C) {Y : Fin 0 → C} {P Xmu Qmu : C} (pr : ∀ i, P ⟶ Y i)
    (j : Xmu ⟶ P) (τ : Qmu ⟶ Xmu) (S : ∀ i, F.D (Y i)) :
    Nonempty (markedPointSheaf F pr j τ S ≅ 𝟙_ (F.D Qmu)) :=
  ⟨(F.pull τ).mapIso (Functor.Monoidal.εIso (F.pull j)).symm ≪≫
    (Functor.Monoidal.εIso (F.pull τ)).symm⟩

/-- With one weight (`s = 1`), in every formalism `E_µ ≅ (pr_0 ∘ j)^* S_0`: the external
product of one sheaf is that sheaf pulled back, restricted to `X^µ`.
Catalogue: rt-con-local-system-e-sheaf-e. -/
theorem diagonalComplementSheaf_one_iso {C : Type*} [Category C] [CartesianMonoidalCategory C]
    (F : ShriekSheafFormalism C) {Y : Fin 1 → C} {P Xmu : C} (pr : ∀ i, P ⟶ Y i)
    (j : Xmu ⟶ P) (S : ∀ i, F.D (Y i)) :
    Nonempty (diagonalComplementSheaf F pr j S ≅ (F.pull (j ≫ pr 0)).obj (S 0)) :=
  ⟨(F.pull j).mapIso (ρ_ _) ≪≫ ((F.pullComp j (pr 0)).app (S 0)).symm⟩

open ComplementaryLemmas.ShriekSheaf VanishingAveragingSanity in
/-- For functions on the points over the field with four elements, the `(1, 0)`-summand of
`L^{E,+}_x` for `GL_2` is `A ⊗ E_x` with the shift and the twist `[-|λ|(n-1)]((-|λ|(n-1)/2)) =
[-1]((-1/2))`, which multiply by `4^{1/2} = 2`.
Catalogue: rt-con-pull-back-sheaf-l-e-x-formula. -/
theorem localLaumonSummand_model {Gr : Space F₄}
    (A : {lam : Fin 2 → ℕ // Antitone lam} → valModel.D Gr)
    (Ex : {lam : Fin 2 → ℕ // Antitone lam} → valModel.D (𝟙_ _))
    (g : (rationalPoints F₄).obj Gr) :
    (localLaumonSummand valTwist A Ex wt10).as g =
      2 * ((A wt10).as g * (Ex wt10).as PUnit.unit) := by
  refine (normalize_apply _ _ g).trans (congrArg (· * _) ?_)
  simp only [wt10, Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, add_zero, Nat.cast_one, Nat.cast_ofNat, Int.reduceSub, mul_one,
    neg_neg, zpow_one]

/-- The orbit of `λ = (1, 0, …, 0)` in the affine Grassmannian of `GL_n` is a projective space of
dimension `n - 1`, whose IC sheaf is `ℚ_ℓ[n-1]((n-1)/2)`. There the pull-back of Laumon's sheaf is
the constant sheaf `E_x(λ)`, neither shifted nor twisted. This holds in every formalism in which
the tensor product is commutative and commutes with shifts, as that of `ℓ`-adic sheaves does.
Catalogue: rt-con-pull-back-sheaf-l-e-x-formula. -/
theorem localLaumonSummand_projectiveSpace {C : Type*} [Category C] [CartesianMonoidalCategory C]
    {F : ShriekSheafFormalism C} {κ : Type*} [Field κ] {ι : (FGAlgCat κ)ᵒᵖ ⥤ C} [ι.Full]
    [ι.Faithful] (τ : F.HalfTateTwist ι) {n : ℕ} {Gr : C}
    (A : {lam : Fin n → ℕ // Antitone lam} → F.D Gr)
    (Ex : {lam : Fin n → ℕ // Antitone lam} → F.D (𝟙_ C))
    (lam : {lam : Fin n → ℕ // Antitone lam}) (hlam : ∑ i, lam.1 i = 1)
    (hswap : ∀ X Y : F.D Gr, Nonempty (X ⊗ Y ≅ Y ⊗ X))
    (hshift : ∀ (X Y : F.D Gr) (m : ℤ), Nonempty (X⟦m⟧ ⊗ Y ≅ (X ⊗ Y)⟦m⟧))
    (hA : Nonempty (A lam ≅ (τ.normalize Gr ((n : ℤ) - 1)).obj (𝟙_ (F.D Gr)))) :
    Nonempty (localLaumonSummand τ A Ex lam ≅ (F.pull (toUnit Gr)).obj (Ex lam)) := by
  obtain ⟨e⟩ := hA
  generalize hE : (F.pull (toUnit Gr)).obj (Ex lam) = E
  have hm : -(((∑ i, lam.1 i : ℕ) : ℤ) * ((n : ℤ) - 1)) = -((n : ℤ) - 1) := by
    rw [hlam, Nat.cast_one, one_mul]
  rw [localLaumonSummand, hm, hE]
  generalize (n : ℤ) - 1 = d at e ⊢
  let T (m : ℤ) : F.D Gr := (F.pull (toUnit Gr)).obj (τ.obj m)
  let i₁ : A lam ⊗ E ≅ (T d ⊗ E)⟦d⟧ := (e ≪≫ (shiftFunctor _ d).mapIso (λ_ (T d)) ⊗ᵢ Iso.refl E) ≪≫
    (hshift (T d) E d).some
  let i₂ : (A lam ⊗ E) ⊗ T (-d) ≅ (E ⊗ T d ⊗ T (-d))⟦d⟧ := (i₁ ⊗ᵢ Iso.refl (T (-d))) ≪≫
    (hshift (T d ⊗ E) (T (-d)) d).some ≪≫ (shiftFunctor _ d).mapIso
      (((hswap (T d) E).some ⊗ᵢ Iso.refl (T (-d))) ≪≫ α_ _ _ _)
  let i₃ : T d ⊗ T (-d) ≅ 𝟙_ (F.D Gr) := Functor.Monoidal.μIso (F.pull (toUnit Gr)) _ _ ≪≫
    (F.pull (toUnit Gr)).mapIso ((τ.addIso d (-d)).symm ≪≫ eqToIso (by rw [add_neg_cancel]) ≪≫
      τ.zeroIso) ≪≫ (Functor.Monoidal.εIso (F.pull (toUnit Gr))).symm
  exact ⟨(shiftFunctor _ (-d)).mapIso (i₂ ≪≫ (shiftFunctor _ d).mapIso
    (whiskerLeftIso E i₃ ≪≫ ρ_ E)) ≪≫ (shiftFunctorCompIsoId (F.D Gr) d (-d)
      (add_neg_cancel d)).app E⟩

/-- For `GL_1` (`n - 1 = 0`), in every formalism each summand is `A_λ ⊗ E_x(λ)`, neither shifted
nor twisted.
Catalogue: rt-con-pull-back-sheaf-l-e-x-formula. -/
theorem localLaumonSummand_rankOne_iso {C : Type*} [Category C] [CartesianMonoidalCategory C]
    {F : ShriekSheafFormalism C} {κ : Type*} [Field κ] {ι : (FGAlgCat κ)ᵒᵖ ⥤ C} [ι.Full]
    [ι.Faithful] (τ : F.HalfTateTwist ι) {Gr : C}
    (A : {lam : Fin 1 → ℕ // Antitone lam} → F.D Gr)
    (Ex : {lam : Fin 1 → ℕ // Antitone lam} → F.D (𝟙_ C))
    (lam : {lam : Fin 1 → ℕ // Antitone lam}) :
    Nonempty (localLaumonSummand τ A Ex lam ≅ A lam ⊗ (F.pull (toUnit Gr)).obj (Ex lam)) := by
  have hm : -(((∑ i, lam.1 i : ℕ) : ℤ) * (((1 : ℕ) : ℤ) - 1)) = 0 := by
    simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton,
      Nat.cast_one, sub_self, mul_zero, neg_zero]
  exact ⟨(shiftFunctorZero' (C := F.D Gr) _ hm).app _ ≪≫
    whiskerLeftIso _ ((F.pull (toUnit Gr)).mapIso (eqToIso (congrArg τ.obj hm) ≪≫ τ.zeroIso) ≪≫
      (Functor.Monoidal.εIso (F.pull (toUnit Gr))).symm) ≪≫ ρ_ _⟩

open ComplementaryLemmas.ShriekSheaf VanishingAveragingSanity in
/-- For functions on the points over the field with four elements and `GL_0`, the only dominant
weight is empty and `L^{E,+}_x = A_0 ⊗ E_x(0)`.
Catalogue: rt-con-pull-back-sheaf-l-e-x-formula. -/
theorem localLaumonSheaf_model_rankZero {Gr : Space F₄}
    (A : {lam : Fin 0 → ℕ // Antitone lam} → valModel.D Gr)
    (Ex : {lam : Fin 0 → ℕ // Antitone lam} → valModel.D (𝟙_ _))
    (g : (rationalPoints F₄).obj Gr) :
    (localLaumonSheaf valTwist A Ex).as g = (A wt0).as g * (Ex wt0).as PUnit.unit := by
  have : Unique {lam : Fin 0 → ℕ // Antitone lam} := uniqueOfSubsingleton wt0
  refine (congrFun (Discrete.eq_of_hom (coproductUniqueIso _).hom) g).trans ?_
  rw [show (default : {lam : Fin 0 → ℕ // Antitone lam}) = wt0 from Subsingleton.elim _ _]
  refine (normalize_apply _ _ g).trans ?_
  simp only [Finset.univ_eq_empty, Finset.sum_empty, CharP.cast_eq_zero, zero_mul, neg_zero,
    zpow_zero, one_mul]
  rfl

/-- For `GL_1`, in every formalism with the coproduct, `L^{E,+}_x ≅ ∐_λ A_λ ⊗ E_x(λ)`: every
summand carries its `E_x(λ)`, unshifted.
Catalogue: rt-con-pull-back-sheaf-l-e-x-formula. -/
theorem localLaumonSheaf_rankOne_iso {C : Type*} [Category C] [CartesianMonoidalCategory C]
    {F : ShriekSheafFormalism C} {κ : Type*} [Field κ] {ι : (FGAlgCat κ)ᵒᵖ ⥤ C} [ι.Full]
    [ι.Faithful] (τ : F.HalfTateTwist ι) {Gr : C}
    (A : {lam : Fin 1 → ℕ // Antitone lam} → F.D Gr)
    (Ex : {lam : Fin 1 → ℕ // Antitone lam} → F.D (𝟙_ C))
    [HasCoproductsOfShape {lam : Fin 1 → ℕ // Antitone lam} (F.D Gr)] :
    Nonempty (localLaumonSheaf τ A Ex ≅ ∐ fun lam => A lam ⊗ (F.pull (toUnit Gr)).obj (Ex lam)) :=
  ⟨Sigma.mapIso fun lam => (localLaumonSummand_rankOne_iso τ A Ex lam).some⟩

open CategoryTheory.ShriekSheafFormalism.LocalFourierModel (repModel repLift DenseGal)

/-- An object of a product category is zero when both components are. -/
theorem isZero_prod_mk {A B : Type*} [Category A] [Category B] {X : A × B} (h₁ : IsZero X.1)
    (h₂ : IsZero X.2) : IsZero X :=
  ⟨fun Y => ⟨⟨⟨(h₁.to_ Y.1, h₂.to_ Y.2)⟩, fun _ => Prod.ext (h₁.eq_of_src _ _)
      (h₂.eq_of_src _ _)⟩⟩,
    fun Y => ⟨⟨⟨(h₁.from_ Y.1, h₂.from_ Y.2)⟩, fun _ => Prod.ext (h₁.eq_of_tgt _ _)
      (h₂.eq_of_tgt _ _)⟩⟩⟩

/-- The second component of a zero object of a product category is zero. -/
theorem isZero_snd_of_isZero {A B : Type*} [Category A] [Category B] {X : A × B}
    (h : IsZero X) : IsZero X.2 :=
  ⟨fun Y => ⟨⟨⟨(h.to_ (X.1, Y)).2⟩, fun f => congrArg Prod.snd
      (h.eq_of_src ((𝟙 X.1, f) : X ⟶ (X.1, Y)) (h.to_ (X.1, Y)))⟩⟩,
    fun Y => ⟨⟨⟨(h.from_ (X.1, Y)).2⟩, fun f => congrArg Prod.snd
      (h.eq_of_tgt ((𝟙 X.1, f) : (X.1, Y) ⟶ X) (h.from_ (X.1, Y)))⟩⟩⟩

/-- The second component of a mono of a product category is mono. -/
theorem mono_snd {A B : Type*} [Category A] [Category B] {X Y : A × B} (f : X ⟶ Y) [Mono f] :
    Mono f.2 :=
  ⟨fun {Z} g h w => congrArg Prod.snd (Mono.right_cancellation (f := f)
    ((𝟙 X.1, g) : ((X.1, Z) : A × B) ⟶ X) (𝟙 X.1, h) (Prod.ext rfl w))⟩

/-- The second component of an epi of a product category is epi. -/
theorem epi_snd {A B : Type*} [Category A] [Category B] {X Y : A × B} (f : X ⟶ Y) [Epi f] :
    Epi f.2 :=
  ⟨fun {Z} g h w => congrArg Prod.snd (Epi.left_cancellation (f := f)
    ((𝟙 Y.1, g) : Y ⟶ ((Y.1, Z) : A × B)) (𝟙 Y.1, h) (Prod.ext rfl w))⟩

/-- A morphism of a product category with both components mono is mono. -/
theorem mono_prod_mk {A B : Type*} [Category A] [Category B] {X Y : A × B} (f : X ⟶ Y)
    [Mono f.1] [Mono f.2] : Mono f :=
  ⟨fun _ _ w => Prod.ext (Mono.right_cancellation (f := f.1) _ _ (congrArg Prod.fst w))
    (Mono.right_cancellation (f := f.2) _ _ (congrArg Prod.snd w))⟩

/-- The zero representation of `DenseGal` over `ℚ₃`. -/
def zeroRep : FDRep ℚ_[3] DenseGal := FDRep.of (Representation.trivial ℚ_[3] DenseGal PUnit.{1})

/-- The zero representation is a zero object of `Rep_{ℚ₃}(DenseGal)`. -/
theorem isZero_zeroRep : IsZero zeroRep := by
  rw [IsZero.iff_id_eq_zero]
  ext x
  exact Subsingleton.elim (α := PUnit.{1}) _ _

/-- `Perv(U) = Rep_{ℚ₃}(DenseGal)` inside `D(U) = D₀(U) × Rep_{ℚ₃}(DenseGal)` (`repModel`),
as `V ↦ (c, V)` for a fixed complex `c ∈ D₀(U)`. -/
def stratumReal (U : Type) (c : LocalFourierModel.model.D U) :
    FDRep ℚ_[3] DenseGal ⥤ repModel.D U :=
  ((Functor.const _).obj c).prod' repLift.functor

/-- `V ↦ (c, V)` is fully faithful. -/
def stratumRealFullyFaithful (U : Type) (c : LocalFourierModel.model.D U) :
    (stratumReal U c).FullyFaithful where
  preimage f := repLift.fullyFaithfulFunctor.preimage f.2
  map_preimage f := Prod.ext (Subsingleton.elim _ _) (repLift.fullyFaithfulFunctor.map_preimage f.2)
  preimage_map _ := Functor.FullyFaithful.preimage_map _ _

instance (U : Type) (c : LocalFourierModel.model.D U) : (stratumReal U c).Full :=
  (stratumRealFullyFaithful U c).full

instance (U : Type) (c : LocalFourierModel.model.D U) : (stratumReal U c).Faithful :=
  (stratumRealFullyFaithful U c).faithful

/-- `ℚ_ℓ[-1]` in `D₀(U)`: degree `1`, trace `1`. -/
abbrev constNegOne (U : Type) : LocalFourierModel.model.D U :=
  ⟨(Multiplicative.ofAdd 1, fun _ => 1)⟩

/-- In the model closure `Perv(U) × Perv(boundary)` with `j^* = Prod.fst` (not an equivalence),
an object `B` has no nonzero subobject or quotient killed by `j^*` (the Goresky–MacPherson
conditions of `j_{!*}`) iff its boundary summand is `0`: `(ℚ₃, ℚ₃)`, which `j_*` or `j_!` could
give, is excluded.
Catalogue: rt-con-b-x-intersection-cohomology-sheaf-stratum-coh-n-m. -/
theorem gmConditions_model_iff (B : FDRep ℚ_[3] DenseGal × FDRep ℚ_[3] DenseGal) :
    ((∀ {A : FDRep ℚ_[3] DenseGal × FDRep ℚ_[3] DenseGal} (f : A ⟶ B) [Mono f],
        IsZero A.1 → IsZero A) ∧
      (∀ {A : FDRep ℚ_[3] DenseGal × FDRep ℚ_[3] DenseGal} (g : B ⟶ A) [Epi g],
        IsZero A.1 → IsZero A)) ↔ IsZero B.2 := by
  refine ⟨fun h => ?_, fun h => ⟨fun f _ hA => ?_, fun g _ hA => ?_⟩⟩
  · let f : ((zeroRep, B.2) : FDRep ℚ_[3] DenseGal × FDRep ℚ_[3] DenseGal) ⟶ B := (0, 𝟙 B.2)
    have : Mono f.1 := isZero_zeroRep.mono _
    have : Mono f := mono_prod_mk f
    exact isZero_snd_of_isZero (X := (zeroRep, B.2)) (h.1 f isZero_zeroRep)
  · have := mono_snd f
    exact isZero_prod_mk hA (h.of_mono f.2)
  · have := epi_snd g
    exact isZero_prod_mk hA (h.of_epi g.2)

/-- The open stratum `U = Coh_{1,1}(x) = pt/𝔾_m` (dimension `d = -1`) in its closure,
in the model: `Perv(closure) = Perv(U) × Perv(boundary)`, `j^* = Prod.fst` (not an
equivalence), `real : V ↦ (ℚ_ℓ[-1], V)` fully faithful, `const = ℚ₃` (the trivial
representation) and `B_{λ,x} = (ℚ₃, 0)`. -/
def stratumICModel : StratumICSheaf repModel
    (CategoryTheory.Prod.fst (FDRep ℚ_[3] DenseGal) (FDRep ℚ_[3] DenseGal))
    (stratumReal Unit (constNegOne Unit)) (-1) where
  const := 𝟙_ (FDRep ℚ_[3] DenseGal)
  constIso := Iso.refl _
  ext :=
    { obj := (𝟙_ (FDRep ℚ_[3] DenseGal), zeroRep)
      iso := Iso.refl _
      isZero_of_mono := ((gmConditions_model_iff _).2 isZero_zeroRep).1
      isZero_of_epi := ((gmConditions_model_iff _).2 isZero_zeroRep).2 }

/-- In the model, for a closed stratum of dimension `-1` (`j^* = 𝟭`), `B_{λ,x} = ℚ_ℓ[-1]`: the
complex `c` through which `Perv(U)` is realised is forced into degree `1` (the perverse shift
is `[+d]`, `d < 0`), and `B_{λ,x}` is the trivial representation `ℚ₃`.
Catalogue: rt-con-b-x-intersection-cohomology-sheaf-stratum-coh-n-m. -/
theorem StratumICSheaf.obj_model (c : LocalFourierModel.model.D Unit)
    (S : StratumICSheaf repModel (𝟭 (FDRep ℚ_[3] DenseGal)) (stratumReal Unit c) (-1)) :
    c = constNegOne Unit ∧ Nonempty (S.ext.obj ≅ 𝟙_ (FDRep ℚ_[3] DenseGal)) :=
  ⟨Discrete.ext (Discrete.eq_of_hom S.constIso.hom.1),
    ⟨S.ext.iso ≪≫ (stratumRealFullyFaithful Unit c).preimageIso
      (S.constIso ≪≫ Iso.prod (eqToIso (Discrete.ext (Discrete.eq_of_hom S.constIso.inv.1)))
        (Iso.refl _))⟩⟩

/-- In the model, for the open stratum of dimension `-1` in its closure (`j^* = Prod.fst`, not
an equivalence), `B_{λ,x}` has no boundary summand: its component on the boundary is `0`.
Catalogue: rt-con-b-x-intersection-cohomology-sheaf-stratum-coh-n-m. -/
theorem StratumICSheaf.isZero_boundary_model (c : LocalFourierModel.model.D Unit)
    (S : StratumICSheaf repModel
      (CategoryTheory.Prod.fst (FDRep ℚ_[3] DenseGal) (FDRep ℚ_[3] DenseGal))
      (stratumReal Unit c) (-1)) :
    IsZero S.ext.obj.2 :=
  (gmConditions_model_iff S.ext.obj).1 ⟨S.ext.isZero_of_mono, S.ext.isZero_of_epi⟩

/-- If the stratum is empty (every perverse sheaf on it is zero), then `B_{λ,x} = 0`: no extension
but the intermediate one has this property (`j_*` and `j_!` need not be `0`).
Catalogue: rt-con-b-x-intersection-cohomology-sheaf-stratum-coh-n-m. -/
theorem StratumICSheaf.isZero_of_empty {C : Type*} [Category C] [CartesianMonoidalCategory C]
    {F : ShriekSheafFormalism C} {P PU : Type*} [Category P] [Category PU] {j : P ⥤ PU} {U : C}
    {real : PU ⥤ F.D U} [real.Full] [real.Faithful] {d : ℤ} (S : StratumICSheaf F j real d)
    (hU : ∀ Y : PU, IsZero Y) :
    IsZero S.ext.obj :=
  S.ext.isZero_of_mono (𝟙 _) (hU _)

end AlgebraicGeometry.Laumon

end
