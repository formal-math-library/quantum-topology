import Canon.RepresentationTheory.GeometricLanglands.LocSys.RealForm
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.RepresentationTheory.Coinvariants
import Mathlib.RepresentationTheory.Invariants
import Mathlib.RepresentationTheory.Tannaka

universe w v u

open CategoryTheory MonoidalCategory Topology

namespace LocSysRealFormSanity

/-- `2 ∈ ℚˣ`. -/
def twoUnit : ℚˣ := Units.mk0 2 two_ne_zero

/-- The tautological character `ℚˣ → GL(ℚ)`, `u ↦ (v ↦ u v)`. -/
noncomputable def scalarRep : Representation ℚ ℚˣ ℚ :=
  (DistribMulAction.toModuleEnd ℚ ℚ).comp (Units.coeHom ℚ)

theorem scalarRep_apply (g : ℚˣ) (v : ℚ) : scalarRep g v = (g : ℚ) * v := rfl

/-- The scalar embedding `ℚˣ → GL₁(ℚ)`. -/
noncomputable def scalarGL : ℚˣ →* Matrix.GeneralLinearGroup (Fin 1) ℚ :=
  Units.map (Matrix.scalar (Fin 1) : ℚ →+* Matrix (Fin 1) (Fin 1) ℚ).toMonoidHom

/-- `ρ : ℤ → GL₁(ℚ)`, `w ↦ 2^w`. -/
noncomputable def rhoTwo : Multiplicative ℤ →* Matrix.GeneralLinearGroup (Fin 1) ℚ :=
  scalarGL.comp (zpowersHom ℚˣ twoUnit)

theorem rhoTwo_ofAdd_one :
    (rhoTwo (Multiplicative.ofAdd 1) : Matrix (Fin 1) (Fin 1) ℚ) 0 0 = 2 := by
  simp [rhoTwo, scalarGL, twoUnit, Matrix.scalar_apply]

/-- The sign character `a ↦ (-1)^a` of `ℤ` in `S¹`. -/
noncomputable def sgn (a : ℤ) : Circle := (-1 : Circle) ^ a

theorem sgn_add (a b : ℤ) : sgn (a + b) = sgn a * sgn b := zpow_add _ _ _

theorem sgn_neg (a : ℤ) : sgn (-a) = sgn a := by
  rw [sgn, sgn, zpow_neg, ← inv_zpow, inv_neg_one]

theorem sgn_units_smul (u : ℤˣ) (a : ℤ) : sgn (u • a) = sgn a := by
  rcases Int.units_eq_one_or u with h | h <;> simp [h, Units.smul_def, sgn_neg]

theorem sgn_one : sgn 1 = -1 := zpow_one _

theorem sgn_two : sgn 2 = 1 := by
  rw [sgn, zpow_two, neg_one_mul, neg_neg]

theorem neg_one_ne_one_circle : (-1 : Circle) ≠ 1 := fun h => by
  have := congrArg (fun z : Circle => (z : ℂ)) h
  simp only [Circle.coe_neg, Circle.coe_one] at this
  norm_num at this

theorem sq_eq_one_circle {z : Circle} (h : z * z = 1) : z = 1 ∨ z = -1 := by
  have h' : (z : ℂ) * z = 1 := by rw [← Circle.coe_mul, h, Circle.coe_one]
  rcases mul_self_eq_one_iff.1 h' with h1 | h1
  · exact Or.inl (Circle.ext (by simpa using h1))
  · exact Or.inr (Circle.ext (by simpa using h1))

/-- The root `α = 1` with `s_α = -1` (`PGL₂`). -/
def rootsOne : Set (ℤ × ℤˣ) := {(1, -1)}

/-- The root `α = 2` with `s_α = -1` (`SL₂`). -/
def rootsTwo : Set (ℤ × ℤˣ) := {(2, -1)}

/-- The constant section `t(a) = (-1)^a` over the point. -/
noncomputable def signSection : PUnit.{1} → ℤ → Circle := fun _ a => sgn a

/-- The forgetful fibre functor `FDRep ℚ ℚˣ ⥤ FGModuleCat ℚ`. -/
noncomputable def forgetFiber : FiberFunctorWithValues ℚ (FDRep ℚ ℚˣ) (FGModuleCat ℚ) where
  toFunctor := forget₂ (FDRep ℚ ℚˣ) (FGModuleCat ℚ)
  braided := inferInstanceAs (Action.forget (FGModuleCat ℚ) ℚˣ).Braided
  additive := inferInstanceAs (Action.forget (FGModuleCat ℚ) ℚˣ).Additive
  linear := inferInstanceAs ((Action.forget (FGModuleCat ℚ) ℚˣ).Linear ℚ)
  faithful := inferInstanceAs (Action.forget (FGModuleCat ℚ) ℚˣ).Faithful
  preservesFiniteLimits :=
    inferInstanceAs (Limits.PreservesFiniteLimits (Action.forget (FGModuleCat ℚ) ℚˣ))
  preservesFiniteColimits :=
    inferInstanceAs (Limits.PreservesFiniteColimits (Action.forget (FGModuleCat ℚ) ℚˣ))

/-- The tensor automorphism `g` of the forgetful functor (Tannaka). -/
noncomputable def tensorAutOf (g : ℚˣ) : Aut forgetFiber.toFunctor where
  hom := (TannakaDuality.FiniteGroup.equivHom ℚ ℚˣ g).hom.hom
  inv := (TannakaDuality.FiniteGroup.equivHom ℚ ℚˣ g).inv.hom
  hom_inv_id := congrArg LaxMonoidalFunctor.Hom.hom
    (TannakaDuality.FiniteGroup.equivHom ℚ ℚˣ g).hom_inv_id
  inv_hom_id := congrArg LaxMonoidalFunctor.Hom.hom
    (TannakaDuality.FiniteGroup.equivHom ℚ ℚˣ g).inv_hom_id

theorem tensorAutOf_hom (g : ℚˣ) :
    (tensorAutOf g).hom = (TannakaDuality.FiniteGroup.equivHom ℚ ℚˣ g).hom.hom := rfl

theorem tensorAutOf_isMonoidal (g : ℚˣ) : NatTrans.IsMonoidal (tensorAutOf g).hom :=
  (TannakaDuality.FiniteGroup.equivHom ℚ ℚˣ g).hom.isMonoidal

/-- The tautological character as an object of `FDRep ℚ ℚˣ`. -/
noncomputable abbrev scalarFDRep : FDRep ℚ ℚˣ := FDRep.of scalarRep

/-- The cameral cover of a point by a point. -/
def pt : PUnit.{1} → PUnit.{1} := fun _ => PUnit.unit

/-- The fibre of `T_R` at the branch point for `SL₂`. -/
abbrev branchFibre : Subgroup (PUnit.{1} → ℤ → Circle) :=
  CameralCover.torusFunctions rootsTwo (pt ⁻¹' {PUnit.unit})

theorem rhoTwo_ofAdd (a : ℤ) :
    (rhoTwo (Multiplicative.ofAdd a) : Matrix (Fin 1) (Fin 1) ℚ) 0 0 = 2 ^ a := by
  change (Matrix.scalar (Fin 1) ((twoUnit ^ a : ℚˣ) : ℚ)) 0 0 = 2 ^ a
  simp [Units.val_zpow_eq_zpow_val, twoUnit]

/-- `ρ : ℤ × ℤ → GL₁(ℚ)`, `(a, b) ↦ 2^a`. -/
noncomputable def rhoFst : Multiplicative (ℤ × ℤ) →* Matrix.GeneralLinearGroup (Fin 1) ℚ :=
  rhoTwo.comp (AddMonoidHom.toMultiplicative (AddMonoidHom.fst ℤ ℤ))

/-- `deg = snd : ℤ × ℤ → ℤ`. -/
def degSnd : Multiplicative (ℤ × ℤ) →* Multiplicative ℤ :=
  AddMonoidHom.toMultiplicative (AddMonoidHom.snd ℤ ℤ)

theorem infinite_range_two_zpow : (Set.range fun a : ℤ => (2 : ℚ) ^ a).Infinite :=
  Set.infinite_range_of_injective (zpow_right_injective₀ (by norm_num) (by norm_num))

theorem units_neg_one_smul_ne (y : ℤˣ) : (-1 : ℤˣ) • y ≠ y := by
  rcases Int.units_eq_one_or y with rfl | rfl <;> decide

/-- The unramified cameral cover of a point: `E = ℤˣ`, a free `ℤˣ`-orbit. -/
def unitsPt : ℤˣ → Unit := fun _ => ()

/-- The section `t_z(y)(a) = z^{y a}` of `Λ ⊗ S¹` on the free orbit `E = ℤˣ`. -/
noncomputable def torusChar (z : Circle) : ℤˣ → ℤ → Circle := fun y a => z ^ ((y : ℤ) * a)

open scoped Classical in
/-- On the Sierpiński space `Prop`: `1` at the open point `True`, `(-1)^a` at `False`. -/
noncomputable def sierSection : Prop → ℤ → Circle := fun y a => if y then 1 else sgn a

/-- The unit object has trivial monodromy group, for every fibre functor. -/
theorem monodromyGroup_unit {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C]
    [Linear k C] [MonoidalCategory C] [BraidedCategory C]
    (ω : FiberFunctorWithValues k C (FGModuleCat.{w} k)) : ω.monodromyGroup (𝟙_ C) = ⊥ := by
  refine eq_bot_iff.2 fun g hg => ?_
  obtain ⟨θ, hθ, rfl⟩ := FiberFunctorWithValues.mem_monodromyGroup.1 hg
  have h : θ.hom.app (𝟙_ C) = 𝟙 _ := by
    rw [← cancel_epi (Functor.LaxMonoidal.ε ω.toFunctor), hθ.unit, Category.comp_id]
  exact Subgroup.mem_bot.2 (Iso.ext h)

set_option backward.isDefEq.respectTransparency.types false in
/-- `2 ∈ ℚˣ` acts on the tautological character by `2 ≠ 1`, and lies in its monodromy group. -/
theorem monodromyGroup_scalarFDRep :
    (tensorAutOf twoUnit).app scalarFDRep ∈ forgetFiber.monodromyGroup scalarFDRep ∧
      @Ne (Aut (forgetFiber.toFunctor.obj scalarFDRep)) ((tensorAutOf twoUnit).app scalarFDRep)
        1 := by
  refine ⟨⟨tensorAutOf twoUnit, tensorAutOf_isMonoidal twoUnit, rfl⟩, fun h => ?_⟩
  have h1 := congrArg (fun e : Aut (forgetFiber.toFunctor.obj scalarFDRep) =>
    (show ℚ from e.hom.hom.hom (1 : ℚ))) h
  have h2 : (2 : ℚ) * 1 = 1 := h1
  norm_num at h2

/-- The closure contains the geometric monodromy. -/
theorem subset_geometricMonodromyClosure {K : Type*} [Field K] {n : ℕ} {Γ : Type*} [Group Γ]
    (ρ : Γ →* Matrix.GeneralLinearGroup (Fin n) K) (deg : Γ →* Multiplicative ℤ) :
    ρ '' deg.ker ⊆ ρ.geometricMonodromyClosure deg := by
  intro g hg
  simp only [MonoidHom.geometricMonodromyClosure, Set.mem_ofPred_eq,
    MvPolynomial.mem_zeroLocus_iff]
  intro P hP
  exact (MvPolynomial.mem_vanishingIdeal_iff.1 hP) _ ⟨g, hg, rfl⟩

/-- Trivial geometric `π₁`: `G⁰ = {1}`, although `ρ(W) = 2^ℤ` is infinite. -/
theorem geometricMonodromyClosure_rhoTwo :
    rhoTwo.geometricMonodromyClosure (MonoidHom.id _) = {1} := by
  ext g
  rw [Set.mem_singleton_iff]
  constructor
  · intro hg
    simp only [MonoidHom.geometricMonodromyClosure, Set.mem_ofPred_eq,
      MvPolynomial.mem_zeroLocus_iff] at hg
    have hP : (MvPolynomial.X (0, 0) - 1 : MvPolynomial (Fin 1 × Fin 1) ℚ) ∈
        MvPolynomial.vanishingIdeal ℚ ((fun h : Matrix.GeneralLinearGroup (Fin 1) ℚ =>
          fun ij : Fin 1 × Fin 1 => (h : Matrix (Fin 1) (Fin 1) ℚ) ij.1 ij.2) ''
            (rhoTwo '' (MonoidHom.id (Multiplicative ℤ)).ker)) := by
      rw [MvPolynomial.mem_vanishingIdeal_iff]
      rintro _ ⟨_, ⟨w, hw, rfl⟩, rfl⟩
      simp only [SetLike.mem_coe, MonoidHom.mem_ker, MonoidHom.id_apply] at hw
      subst hw
      simp
    have h := hg _ hP
    simp only [map_sub, MvPolynomial.aeval_X, map_one, sub_eq_zero] at h
    refine Matrix.GeneralLinearGroup.ext fun i j => ?_
    fin_cases i; fin_cases j
    simpa using h
  · rintro rfl
    exact subset_geometricMonodromyClosure _ _ ⟨1, one_mem _, map_one _⟩

/-- The closure is strictly bigger than the image: for `Γ = ℤ × ℤ`, `deg = snd` and
`ρ(a, b) = 2^a`, `G⁰ = GL₁(ℚ)` (a polynomial vanishing at every `2^a` is `0`), while
`-1 ∉ ρ(ker deg) = 2^ℤ`. -/
theorem geometricMonodromyClosure_rhoFst :
    rhoFst.geometricMonodromyClosure degSnd = Set.univ ∧
      (-1 : Matrix.GeneralLinearGroup (Fin 1) ℚ) ∉ rhoFst '' degSnd.ker := by
  refine ⟨Set.eq_univ_of_forall fun g => ?_, ?_⟩
  · simp only [MonoidHom.geometricMonodromyClosure, Set.mem_ofPred_eq,
      MvPolynomial.mem_zeroLocus_iff]
    intro P hP
    suffices h : P = 0 by rw [h, map_zero]
    refine MvPolynomial.funext_set (fun _ => Set.range fun a : ℤ => (2 : ℚ) ^ a)
      (fun _ => infinite_range_two_zpow) fun x hx => ?_
    obtain ⟨a, ha⟩ := hx (0, 0) (Set.mem_univ _)
    rw [map_zero]
    refine (MvPolynomial.mem_vanishingIdeal_iff.1 hP) x
      ⟨rhoFst (Multiplicative.ofAdd (a, 0)), ⟨_, rfl, rfl⟩, funext fun ij => ?_⟩
    obtain ⟨⟨i, j⟩, rfl⟩ : ∃ ij' : Fin 1 × Fin 1, ij' = ij := ⟨ij, rfl⟩
    fin_cases i; fin_cases j
    exact (rhoTwo_ofAdd a).trans ha
  · rintro ⟨w, -, hw⟩
    have h := congrArg (fun g : Matrix.GeneralLinearGroup (Fin 1) ℚ =>
      (g : Matrix (Fin 1) (Fin 1) ℚ) 0 0) hw
    change (rhoTwo (Multiplicative.ofAdd (Multiplicative.toAdd w).1) : Matrix (Fin 1) (Fin 1) ℚ)
      0 0 = ((-1 : Matrix.GeneralLinearGroup (Fin 1) ℚ) : Matrix (Fin 1) (Fin 1) ℚ) 0 0 at h
    rw [rhoTwo_ofAdd] at h
    have hpos : (0 : ℚ) < 2 ^ (Multiplicative.toAdd w).1 := zpow_pos (by norm_num) _
    norm_num [h] at hpos

/-- In the example, `G` is the graph of `ρ` (`≅ ℤ`): generated by the `(ρ w, w)` alone. -/
theorem algebraicMonodromyGroup_rhoTwo :
    rhoTwo.algebraicMonodromyGroup (MonoidHom.id _) =
      Subgroup.closure (Set.range fun w => (rhoTwo w, w)) := by
  apply le_antisymm
  · rw [MonoidHom.algebraicMonodromyGroup, Subgroup.closure_le]
    rintro _ (⟨g, hg, rfl⟩ | ⟨w, rfl⟩)
    · rw [geometricMonodromyClosure_rhoTwo, Set.mem_singleton_iff] at hg
      subst hg
      exact one_mem _
    · exact Subgroup.subset_closure ⟨w, rfl⟩
  · exact Subgroup.closure_mono Set.subset_union_right

/-- `G` is not `G⁰ × ℤ`: `(1, 1) ∉ G`. -/
theorem one_ofAdd_one_not_mem_algebraicMonodromyGroup :
    ((1 : Matrix.GeneralLinearGroup (Fin 1) ℚ), Multiplicative.ofAdd (1 : ℤ)) ∉
      rhoTwo.algebraicMonodromyGroup (MonoidHom.id _) := by
  rw [algebraicMonodromyGroup_rhoTwo]
  intro h
  have hle : Subgroup.closure (Set.range fun w => (rhoTwo w, w)) ≤
      MonoidHom.eqLocus (MonoidHom.fst _ _) (rhoTwo.comp (MonoidHom.snd _ _)) := by
    rw [Subgroup.closure_le]
    rintro _ ⟨w, rfl⟩
    exact rfl
  have h1 : (1 : Matrix.GeneralLinearGroup (Fin 1) ℚ) = rhoTwo (Multiplicative.ofAdd 1) := hle h
  have h2 := congrArg (fun g : Matrix.GeneralLinearGroup (Fin 1) ℚ =>
    (g : Matrix (Fin 1) (Fin 1) ℚ) 0 0) h1
  simp only [rhoTwo_ofAdd_one, Matrix.GeneralLinearGroup.coe_one, Matrix.one_apply_eq] at h2
  norm_num at h2

/-- Geometric group everything: the largest constant subsheaf of the tautological character
is `0`. -/
theorem toInvariants_scalarRep_top (g : ℚˣ)
    (v : Representation.invariants (scalarRep.comp (⊤ : Subgroup ℚˣ).subtype)) :
    Representation.toInvariants scalarRep ⊤ g v = 0 := by
  have hv := v.2
  rw [Representation.mem_invariants] at hv
  have h2 : (2 : ℚ) * v = v := hv ⟨twoUnit, Subgroup.mem_top _⟩
  have h0 : (v : ℚ) = 0 := by linarith
  apply Subtype.ext
  show scalarRep g (v : ℚ) = 0
  rw [h0, map_zero]

/-- Geometric group trivial: the largest constant quotient is all of `F`, with `2` acting by `2`. -/
theorem toCoinvariants_scalarRep_bot :
    Representation.toCoinvariants scalarRep ⊥ twoUnit (Representation.Coinvariants.mk _ 1) ≠
      Representation.Coinvariants.mk _ 1 := by
  rw [Representation.toCoinvariants_mk, Ne, Representation.Coinvariants.mk_eq_iff]
  intro h
  have hle : Representation.Coinvariants.ker (scalarRep.comp (⊥ : Subgroup ℚˣ).subtype) ≤ ⊥ := by
    rw [Representation.Coinvariants.ker, Submodule.span_le]
    rintro _ ⟨⟨⟨n, hn⟩, v⟩, rfl⟩
    rw [Subgroup.mem_bot] at hn
    subst hn
    simp
  have h' : scalarRep twoUnit 1 - 1 = 0 := (Submodule.mem_bot ℚ).1 (hle h)
  rw [scalarRep_apply] at h'
  norm_num [twoUnit] at h'

/-- `(Bool, not)`: a fixed point of the identity involution of `Type`. -/
def boolFlip : InvolutionFixedObject (𝟭 (Type)) (Functor.leftUnitor (𝟭 (Type))) where
  obj := Bool
  iso := Equiv.toIso ⟨fun b => !b, fun b => !b, Bool.not_not, Bool.not_not⟩
  cocycle := by ext b; cases b <;> rfl

/-- `(Bool, id)`: a fixed point of the identity involution of `Type`. -/
def boolId : InvolutionFixedObject (𝟭 (Type)) (Functor.leftUnitor (𝟭 (Type))) where
  obj := Bool
  iso := Iso.refl Bool
  cocycle := rfl

/-- The nontrivial automorphism `not` of `(Bool, not)`: a morphism of real forms commuting with
the real structure. -/
def flipNot : InvolutionFixedObject.Hom boolFlip boolFlip where
  hom := boolFlip.iso.hom
  comm := by ext b; cases b <;> rfl

/-- `flipNot` is not the identity morphism. -/
theorem flipNot_ne_id : flipNot.hom ≠ 𝟙 boolFlip.obj := fun h => by
  have := ConcreteCategory.congr_hom h true
  exact Bool.false_ne_true this

/-- For the identity involution, the structure isomorphism squares to the identity. -/
theorem iso_hom_iso_hom_of_identity
    (F : InvolutionFixedObject (𝟭 (Type)) (Functor.leftUnitor (𝟭 (Type)))) (x : F.obj) :
    F.iso.hom (F.iso.hom x) = x := by
  simpa using ConcreteCategory.congr_hom F.cocycle x

/-- Morphisms `(Bool, not) ⟶ (Bool, id)` are constant. -/
theorem hom_boolFlip_boolId_const (f : boolFlip ⟶ boolId) :
    InvolutionFixedObject.Hom.hom f true = InvolutionFixedObject.Hom.hom f false :=
  (ConcreteCategory.congr_hom (InvolutionFixedObject.Hom.comm f) true).symm

/-- A non-identity involution: `(Fin 2, Bool)` with
`φ = (finTwoEquiv, finTwoEquiv⁻¹) : (Fin 2, Bool) ≅ (Bool, Fin 2)`, a fixed point of the factor
swap of `Type × Type` (the shadow of `θ` for a complex group considered as a real group, whose
complexification is `G × G` with `θ` exchanging the factors; Ben-Zvi–Nadler, Thm. 4.25, p. 27). -/
def swapFinTwoBool :
    InvolutionFixedObject (CategoryTheory.Prod.swap (Type) (Type))
    (CategoryTheory.Prod.symmetry (Type) (Type)) where
  obj := (Fin 2, Bool)
  iso := Iso.prod finTwoEquiv.toIso finTwoEquiv.symm.toIso
  cocycle := by
    refine Prod.ext ?_ ?_
    · ext b; fin_cases b <;> rfl
    · ext b; cases b <;> rfl

/-- `(rev, not)`: a non-identity automorphism of `swapFinTwoBool`, commuting with `φ`. -/
def swapRevNot : InvolutionFixedObject.Hom swapFinTwoBool swapFinTwoBool where
  hom := (TypeCat.ofHom (Fin.rev : Fin 2 → Fin 2), TypeCat.ofHom (fun b => !b : Bool → Bool))
  comm := by
    refine Prod.ext ?_ ?_
    · ext (b : Fin 2); fin_cases b <;> rfl
    · ext b; cases b <;> rfl

/-- `swapRevNot` is not the identity morphism. -/
theorem swapRevNot_ne_id : swapRevNot.hom ≠ 𝟙 swapFinTwoBool.obj := fun h => by
  have := ConcreteCategory.congr_hom (congrArg Prod.snd h) true
  exact Bool.false_ne_true this

/-- A fixed point `((A, B), (φ, ψ))` of the swap has `ψ ∘ φ = 1`: it is `(A, B, A ≅ B)`. -/
theorem swap_iso_hom_fst_snd
    (F : InvolutionFixedObject (CategoryTheory.Prod.swap (Type) (Type))
    (CategoryTheory.Prod.symmetry (Type) (Type))) :
    F.iso.hom.1 ≫ F.iso.hom.2 = 𝟙 F.obj.1 := by
  simpa using congrArg Prod.fst F.cocycle

section RealForm

open AlgebraicGeometry CartesianMonoidalCategory Limits

variable {X S : Scheme.{u}} {p : X ⟶ S} {𝒢 B : Over X} [GrpObj 𝒢] [GrpObj B]

/-- The real structure `φ` of a real point of `Bun_G` is inverse to `e ∘ σ(φ)` (the cocycle). -/
theorem bunRealForm_iso_inv {σ : Bun p 𝒢 ⥤ Bun p 𝒢} {e : σ ⋙ σ ≅ 𝟭 _}
    {h : σ ⋙ Bun.toBase ≅ Bun.toBase} (F : Bun.RealForm e h) :
    σ.map F.obj.iso.hom ≫ e.hom.app F.obj.obj = F.obj.iso.inv := by
  rw [← cancel_epi F.obj.iso.hom, Iso.hom_inv_id]
  exact F.obj.cocycle

/-- For the identity involution of `Bun_G`, the real structure squares to the identity and leaves
the test scheme fixed. -/
theorem bunRealForm_of_identity
    (F : Bun.RealForm (Functor.leftUnitor (𝟭 (Bun p 𝒢))) (Functor.leftUnitor Bun.toBase)) :
    F.obj.iso.hom ≫ F.obj.iso.hom = 𝟙 F.obj.obj ∧ Bun.Hom.base F.obj.iso.hom = 𝟙 _ :=
  ⟨by simpa using F.obj.cocycle, (Category.comp_id _).symm.trans F.property⟩

/-- For the trivial involution every `G`-bundle is real (split real form). -/
theorem bunRealForm_exists_of_trivial (a : Bun p 𝒢) :
    ∃ F : Bun.RealForm (Functor.leftUnitor (𝟭 (Bun p 𝒢))) (Functor.leftUnitor Bun.toBase),
      F.obj.obj = a :=
  ⟨⟨⟨a, Iso.refl a, by simp⟩, Category.comp_id _⟩, rfl⟩

/-- The projection of a torsor of the trivial group is a monomorphism. -/
theorem mono_proj_of_trivial {Y : Over X} (P : Scheme.Torsor (𝟙_ (Over X)) Y) : Mono P.proj := by
  have hs : ModObj.smul (M := 𝟙_ (Over X)) (X := P.tot) = snd (𝟙_ (Over X)) P.tot := by
    have h1 : (MonObj.one : 𝟙_ (Over X) ⟶ 𝟙_ (Over X)) = 𝟙 _ := toUnit_unique _ _
    have h := ModObj.one_smul (M := 𝟙_ (Over X)) P.tot
    rw [h1] at h
    rw [← leftUnitor_hom]
    exact (Category.id_comp _).symm.trans ((congrArg (· ≫ ModObj.smul (M := 𝟙_ (Over X))
      (X := P.tot)) (id_whiskerRight (𝟙_ (Over X)) P.tot).symm).trans h)
  have hi : IsIso (snd (𝟙_ (Over X)) P.tot) := by rw [← leftUnitor_hom]; infer_instance
  have e : pullback.lift (ModObj.smul (M := 𝟙_ (Over X)) (X := P.tot)) (snd (𝟙_ (Over X)) P.tot)
      P.smul_proj = snd (𝟙_ (Over X)) P.tot ≫ pullback.diagonal P.proj := by
    apply pullback.hom_ext
    · rw [pullback.lift_fst, hs, Category.assoc, pullback.diagonal_fst, Category.comp_id]
    · rw [pullback.lift_snd, Category.assoc, pullback.diagonal_snd, Category.comp_id]
  have h := P.isIso_act
  rw [e] at h
  exact (pullback.isIso_diagonal_iff _).1 (IsIso.of_isIso_comp_left (snd (𝟙_ (Over X)) P.tot) _)

/-- For the trivial group a morphism of bundles is given by the map of the test schemes. -/
theorem bun_hom_ext_of_trivial {a b : Bun p (𝟙_ (Over X))} {f g : a ⟶ b}
    (h : Bun.toBase.map f = Bun.toBase.map g) : f = g :=
  have := mono_proj_of_trivial b.torsor
  Bun.Hom.ext h ((cancel_mono b.torsor.proj).1 (by
    rw [(Bun.Hom.isPullback f).w, (Bun.Hom.isPullback g).w]
    exact congrArg (fun t => a.torsor.proj ≫ (Over.pullback p).map t) h))

/-- If the morphisms of a category over a base are determined by their images in the base, then two
points of a real form with isomorphic underlying objects are isomorphic. -/
theorem nonempty_iso_of_faithful {C D : Type*} [Category C] [Category D] {q : C ⥤ D}
    (hq : ∀ {a b : C} {f g : a ⟶ b}, q.map f = q.map g → f = g) {σ : C ⥤ C} {e : σ ⋙ σ ≅ 𝟭 C}
    {h : σ ⋙ q ≅ q} (F F' : InvolutionFixedObject.OverBase q e h) (f : F.obj.obj ≅ F'.obj.obj) :
    Nonempty (F ≅ F') := by
  have key : ∀ (P Q : InvolutionFixedObject.OverBase q e h) (g : P.obj.obj ⟶ Q.obj.obj),
      P.obj.iso.hom ≫ σ.map g = g ≫ Q.obj.iso.hom := fun P Q g => hq <| by
    have hn := h.hom.naturality g
    rw [← cancel_mono (h.hom.app Q.obj.obj), Functor.map_comp, Functor.map_comp, Category.assoc,
      Category.assoc, Q.property, Category.comp_id]
    change _ ≫ (σ ⋙ q).map g ≫ _ = _
    rw [hn, ← Category.assoc, P.property, Category.id_comp]
  exact ⟨{ hom := ⟨⟨f.hom, key F F' f.hom⟩⟩
           inv := ⟨⟨f.inv, key F' F f.inv⟩⟩
           hom_inv_id := ObjectProperty.hom_ext _ (InvolutionFixedObject.Hom.ext f.hom_inv_id)
           inv_hom_id := ObjectProperty.hom_ext _ (InvolutionFixedObject.Hom.ext f.inv_hom_id) }⟩

/-- For the trivial group the real form has one point over each test scheme: two points whose
bundles are isomorphic are isomorphic, whatever the involution is. -/
theorem bunRealForm_unique_of_trivial_group {σ : Bun p (𝟙_ (Over X)) ⥤ Bun p (𝟙_ (Over X))}
    {e : σ ⋙ σ ≅ 𝟭 _} {h : σ ⋙ Bun.toBase ≅ Bun.toBase} (F F' : Bun.RealForm e h)
    (f : F.obj.obj ≅ F'.obj.obj) : Nonempty (F ≅ F') :=
  nonempty_iso_of_faithful (fun h => bun_hom_ext_of_trivial h) F F' f

variable {i : B ⟶ 𝒢} {ι : Type*} {y : ι → (S ⟶ X)} {hy : ∀ j, y j ≫ p = 𝟙 S}

/-- The real structure of a real point of the parabolic `Bun_G` is inverse to `e ∘ σ(φ)`. -/
theorem bunParabolicRealForm_iso_inv {σ : BunParabolic i y hy ⥤ BunParabolic i y hy}
    {e : σ ⋙ σ ≅ 𝟭 _} {h : σ ⋙ BunParabolic.forget ⋙ Bun.toBase ≅ BunParabolic.forget ⋙ Bun.toBase}
    (F : BunParabolic.RealForm e h) :
    σ.map F.obj.iso.hom ≫ e.hom.app F.obj.obj = F.obj.iso.inv := by
  rw [← cancel_epi F.obj.iso.hom, Iso.hom_inv_id]
  exact F.obj.cocycle

/-- For the identity involution of the parabolic `Bun_G`, the real structure squares to `1` and
leaves the test scheme fixed. -/
theorem bunParabolicRealForm_of_identity
    (F : BunParabolic.RealForm (Functor.leftUnitor (𝟭 (BunParabolic i y hy)))
      (Functor.leftUnitor (BunParabolic.forget ⋙ Bun.toBase))) :
    F.obj.iso.hom ≫ F.obj.iso.hom = 𝟙 F.obj.obj ∧
      Bun.Hom.base (BunParabolic.Hom.bundle F.obj.iso.hom) = 𝟙 _ :=
  ⟨by simpa using F.obj.cocycle, (Category.comp_id _).symm.trans F.property⟩

/-- For the trivial involution every parabolic `G`-bundle is real. -/
theorem bunParabolicRealForm_exists_of_trivial (a : BunParabolic i y hy) :
    ∃ F : BunParabolic.RealForm (Functor.leftUnitor (𝟭 (BunParabolic i y hy)))
      (Functor.leftUnitor (BunParabolic.forget ⋙ Bun.toBase)), F.obj.obj = a :=
  ⟨⟨⟨a, Iso.refl a, by simp⟩, Category.comp_id _⟩, rfl⟩

/-- For the trivial group a morphism of bundles with flags is given by the map of the test schemes. -/
theorem bunParabolic_hom_ext_of_trivial {i : 𝟙_ (Over X) ⟶ 𝟙_ (Over X)}
    {a b : BunParabolic (p := p) i y hy} {f g : a ⟶ b}
    (h : (BunParabolic.forget ⋙ Bun.toBase).map f = (BunParabolic.forget ⋙ Bun.toBase).map g) :
    f = g := by
  have h1 : BunParabolic.Hom.bundle f = BunParabolic.Hom.bundle g := bun_hom_ext_of_trivial h
  refine BunParabolic.Hom.ext h1 (funext fun j => ?_)
  have hE := mono_proj_of_trivial (b.parabolic j).torsor
  have hF : Mono (Bun.fibreSection (y j) (hy j) b.bundle.base) := by
    have : Mono ((Over.forget X).map (Bun.fibreSection (y j) (hy j) b.bundle.base)) :=
      (SplitMono.mk (pullback.fst b.bundle.base.hom p) (pullback.lift_fst _ _ _)).mono
    exact (Over.forget X).mono_of_mono_map this
  have hm : Mono (b.parabolic j).map := by
    have : Mono ((b.parabolic j).map ≫ b.bundle.torsor.proj) := by
      rw [(b.parabolic j).map_proj]; infer_instance
    exact mono_of_mono _ b.bundle.torsor.proj
  rw [← cancel_mono (b.parabolic j).map, ← BunParabolic.Hom.map_comm f j,
    ← BunParabolic.Hom.map_comm g j, h1]

/-- For the trivial group the parabolic real form has one point over each test scheme, too. -/
theorem bunParabolicRealForm_unique_of_trivial_group {i : 𝟙_ (Over X) ⟶ 𝟙_ (Over X)}
    {σ : BunParabolic i y hy ⥤ BunParabolic i y hy} {e : σ ⋙ σ ≅ 𝟭 _}
    {h : σ ⋙ BunParabolic.forget ⋙ Bun.toBase ≅ BunParabolic.forget ⋙ Bun.toBase}
    (F F' : BunParabolic.RealForm e h) (f : F.obj.obj ≅ F'.obj.obj) : Nonempty (F ≅ F') :=
  nonempty_iso_of_faithful (fun h => bunParabolic_hom_ext_of_trivial h) F F' f

end RealForm

/-- Membership of `(-1)^a` in the fibre group over the point. -/
theorem signSection_mem_iff (Φ : Set (ℤ × ℤˣ)) :
    signSection ∈ CameralCover.torusFunctions Φ (Set.univ : Set PUnit.{1}) ↔
      ∀ αs ∈ Φ, sgn αs.1 = 1 := by
  constructor
  · rintro ⟨-, -, -, h⟩ αs hαs
    exact h αs hαs PUnit.unit rfl
  · intro h
    exact ⟨fun y hy => absurd (Set.mem_univ y) hy, fun _ a b => sgn_add a b,
      fun w _ a => (sgn_units_smul w⁻¹ a).symm, fun αs hαs _ _ => h αs hαs⟩

/-- At a branch point: `(-1)^a` is in the fibre of `T̄_R`, not in that of `T_R` for `PGL₂`. -/
theorem torusFunctions_branch :
    signSection ∈ CameralCover.torusFunctions (∅ : Set (ℤ × ℤˣ)) (Set.univ : Set PUnit.{1}) ∧
      signSection ∉ CameralCover.torusFunctions rootsOne (Set.univ : Set PUnit.{1}) := by
  rw [signSection_mem_iff, signSection_mem_iff]
  refine ⟨fun _ h => absurd h (Set.notMem_empty _), fun h => ?_⟩
  have := h (1, -1) rfl
  rw [sgn_one] at this
  exact neg_one_ne_one_circle this

/-- The fibre of `T_R` lies in that of `T̄_R`. -/
theorem torusFunctions_le_empty {E : Type*} [TopologicalSpace E] {W : Type*} [Group W]
    [MulAction W E] {X : Type*} [AddCommGroup X] [DistribMulAction W X] (Φ : Set (X × W))
    (A : Set E) :
    CameralCover.torusFunctions Φ A ≤ CameralCover.torusFunctions (∅ : Set (X × W)) A :=
  fun _ ⟨h₁, h₂, h₃, _⟩ => ⟨h₁, h₂, h₃, fun _ h => absurd h (Set.notMem_empty _)⟩

/-- Sections over the point: `(-1)^a ∈ T̄_R`, `∉ T_R` for `PGL₂`. -/
theorem realTorusSections_branch :
    signSection ∈ CameralCover.realTorusSections pt
        (∅ : Set (ℤ × ℤˣ)) Set.univ ∧
      signSection ∉ CameralCover.realTorusSections pt
        rootsOne Set.univ := by
  refine ⟨Subgroup.mem_inf.2 ⟨torusFunctions_branch.1,
    by intro _ _; exact Filter.Eventually.of_forall fun _ => rfl⟩,
    fun h => torusFunctions_branch.2 (Subgroup.mem_inf.1 h).1⟩

/-- `T_R ⊆ T̄_R`. -/
theorem realTorusSections_le_empty {E C : Type*} [TopologicalSpace E] (p : E → C) {W : Type*}
    [Group W] [MulAction W E] {X : Type*} [AddCommGroup X] [DistribMulAction W X]
    (Φ : Set (X × W)) (U : Set C) :
    CameralCover.realTorusSections p Φ U ≤ CameralCover.realTorusSections p (∅ : Set (X × W)) U :=
  inf_le_inf_right _ (torusFunctions_le_empty Φ _)

/-- `SL₂` at a branch point: `(-1)^a ∈ T_R` (as `(-1)^2 = 1`) but `∉ T_R^o`: the fibre
`{±1}` is disconnected. -/
theorem realTorusIdentitySections_branch :
    signSection ∈ CameralCover.realTorusSections pt
        rootsTwo Set.univ ∧
      signSection ∉ CameralCover.realTorusIdentitySections pt
        rootsTwo Set.univ := by
  have hT : signSection ∈ CameralCover.torusFunctions rootsTwo (Set.univ : Set PUnit.{1}) :=
    (signSection_mem_iff _).2 fun αs h => by
      obtain rfl := Set.mem_singleton_iff.1 h; exact sgn_two
  refine ⟨Subgroup.mem_inf.2 ⟨hT, by intro _ _; exact Filter.Eventually.of_forall fun _ => rfl⟩,
    fun h => ?_⟩
  have h2 := (Subgroup.mem_inf.1 h).2
  rw [Subgroup.mem_iInf] at h2
  have h3 := h2 PUnit.unit
  rw [Subgroup.mem_iInf] at h3
  have h4 := h3 (Set.mem_univ _)
  rw [Subgroup.mem_comap] at h4
  obtain ⟨g, hg, hgs⟩ := Subgroup.mem_map.1 h4
  let φ : branchFibre → Circle := fun f => (f : PUnit.{1} → ℤ → Circle) PUnit.unit 1
  have hφ : Continuous φ :=
    (continuous_apply 1).comp ((continuous_apply PUnit.unit).comp continuous_subtype_val)
  have hval : ∀ f : branchFibre, φ f = 1 ∨ φ f = -1 := fun f => by
    obtain ⟨_, h₂, h₃, _⟩ := f.2
    have hsym : (f : PUnit.{1} → ℤ → Circle) PUnit.unit (-1) =
        (f : PUnit.{1} → ℤ → Circle) PUnit.unit 1 := by
      have h := h₃ (-1 : ℤˣ) PUnit.unit 1
      have hm : ((-1 : ℤˣ)⁻¹ • (1 : ℤ)) = -1 := by simp [Units.smul_def]
      rw [hm] at h
      exact h.symm
    have h0 : (f : PUnit.{1} → ℤ → Circle) PUnit.unit 0 = 1 := by
      have := h₂ PUnit.unit 0 0
      simpa using this
    apply sq_eq_one_circle
    have := h₂ PUnit.unit 1 (-1)
    rw [add_neg_cancel, h0, hsym] at this
    exact this.symm
  have hS : IsClopen {f : branchFibre | φ f = 1} := by
    refine ⟨isClosed_singleton.preimage hφ, ?_⟩
    have : {f : branchFibre | φ f = 1} = φ ⁻¹' {(-1 : Circle)}ᶜ := by
      ext f
      rcases hval f with h1 | h1 <;> simp [h1, neg_one_ne_one_circle, neg_one_ne_one_circle.symm]
    rw [this]
    exact isOpen_compl_singleton.preimage hφ
  have hsub := hS.connectedComponent_subset (x := (1 : branchFibre)) rfl
  have hg1 : φ g = 1 := hsub hg
  have hgs' := congrFun hgs PUnit.unit
  rw [Subgroup.coe_subtype] at hgs'
  have hval1 : (g : PUnit.{1} → ℤ → Circle) PUnit.unit = signSection PUnit.unit :=
    hgs'.trans (Set.mulIndicator_of_mem
      (show PUnit.unit ∈ pt ⁻¹' {PUnit.unit} from rfl) _)
  have hgm : φ g = -1 := by
    show (g : PUnit.{1} → ℤ → Circle) PUnit.unit 1 = -1
    rw [hval1]
    exact sgn_one
  exact neg_one_ne_one_circle (hgm.symm.trans hg1)

/-- At an unramified point (`W = ℤˣ` acting freely on `E = ℤˣ`): the fibres of `T_R` and `T̄_R`
agree, and every `t_z(y)(a) = z^{y a}` (e.g. `z = i`, not `±1`-valued) lies in `T_R^o`. -/
theorem realTorusIdentitySections_unramified :
    CameralCover.torusFunctions rootsOne (Set.univ : Set ℤˣ) =
        CameralCover.torusFunctions (∅ : Set (ℤ × ℤˣ)) (Set.univ : Set ℤˣ) ∧
      ∀ z : Circle, torusChar z ∈ CameralCover.realTorusIdentitySections unitsPt rootsOne
        Set.univ := by
  have hfib : ∀ A : Set ℤˣ, CameralCover.torusFunctions rootsOne A =
      CameralCover.torusFunctions (∅ : Set (ℤ × ℤˣ)) A := fun A =>
    le_antisymm (torusFunctions_le_empty _ _) fun f ⟨h₁, h₂, h₃, _⟩ =>
      ⟨h₁, h₂, h₃, fun αs hαs y hy => by
        obtain rfl := Set.mem_singleton_iff.1 hαs
        exact absurd hy (units_neg_one_smul_ne y)⟩
  have hmem : ∀ (A : Set ℤˣ), (∀ y, y ∈ A) → ∀ z : Circle,
      torusChar z ∈ CameralCover.torusFunctions rootsOne A := fun A hA z => by
    rw [hfib]
    refine ⟨fun y hy => absurd (hA y) hy, fun y a b => ?_, fun w y a => ?_,
      fun _ h => absurd h (Set.notMem_empty _)⟩
    · simp only [torusChar, mul_add, zpow_add]
    · simp only [torusChar, Units.smul_def, smul_eq_mul, Units.val_mul, Int.units_inv_eq_self]
      congr 1; ring
  refine ⟨hfib _, fun z => Subgroup.mem_inf.2 ⟨Subgroup.mem_inf.2 ⟨hmem _ (fun _ => trivial) z,
    fun y _ => by rw [nhds_discrete, Filter.eventually_pure]⟩, ?_⟩⟩
  rw [Subgroup.mem_iInf]
  intro x
  rw [Subgroup.mem_iInf]
  intro _
  rw [Subgroup.mem_comap]
  let F := CameralCover.torusFunctions rootsOne (unitsPt ⁻¹' {x})
  let ψ : Circle → F := fun w => ⟨torusChar w, hmem _ (fun _ => rfl) w⟩
  have hψ : Continuous ψ := Continuous.subtype_mk (continuous_pi fun y => continuous_pi fun a =>
    continuous_zpow _) _
  have h1 : ψ 1 = 1 := Subtype.ext (funext fun y => funext fun a => one_zpow _)
  have hcc : ψ z ∈ Subgroup.connectedComponentOfOne F :=
    (isConnected_range hψ).isPreconnected.subset_connectedComponent ⟨1, h1⟩ ⟨z, rfl⟩
  refine Subgroup.mem_map.2 ⟨ψ z, hcc, funext fun y => ?_⟩
  exact (Set.mulIndicator_of_mem (show y ∈ unitsPt ⁻¹' {x} from rfl) _).symm

/-- Local constancy: on the Sierpiński space `Prop` over a point, the section that is `1` at
`True` and `(-1)^a` at `False` lies in the fibre-wise group but is not a section of `T̄_R`
(the only open set containing `False` is `Prop`). -/
theorem sierSection_not_mem_realTorusSections :
    sierSection ∈ CameralCover.torusFunctions (W := Unit) (∅ : Set (ℤ × Unit))
        (Set.univ : Set Prop) ∧
      sierSection ∉ CameralCover.realTorusSections (W := Unit) (C := Unit) (fun _ => ())
        (∅ : Set (ℤ × Unit)) Set.univ := by
  refine ⟨⟨fun y hy => absurd (Set.mem_univ y) hy, fun y a b => ?_, fun _ _ _ => rfl,
    fun _ h => absurd h (Set.notMem_empty _)⟩, fun h => ?_⟩
  · by_cases hy : y <;> simp [sierSection, hy, sgn_add]
  · have h' := (Subgroup.mem_inf.1 h).2 False (Set.mem_univ _)
    rw [nhds_false, Filter.eventually_top] at h'
    have h1 := congrFun (h' True) 1
    simp [sierSection, sgn_one] at h1
    exact neg_one_ne_one_circle h1.symm

end LocSysRealFormSanity
