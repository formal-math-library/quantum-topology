import Canon.AlgebraicGeometry.CharacterVariety.Betti
import Mathlib.Analysis.Complex.Circle
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.GroupTheory.Abelianization.Defs

universe u

open CategoryTheory

namespace RT.Witnesses.AlgebraicGeometry.CharacterVariety.Betti

open _root_.AlgebraicGeometry.Space

/-- The multiplicative group `𝔾_m = GL_1 : A ↦ Aˣ`. -/
noncomputable def unitsFunctor (k : CommRingCat.{u}) : CommAlgCat.{u} k ⥤ GrpCat.{u} where
  obj A := GrpCat.of Aˣ
  map f := GrpCat.ofHom (Units.map f.hom.toMonoidHom)
  map_id _ := GrpCat.hom_ext (MonoidHom.ext fun _ => Units.ext rfl)
  map_comp _ _ := GrpCat.hom_ext (MonoidHom.ext fun _ => Units.ext rfl)

/-- `Hom(Γ, 𝔾_m)` is corepresented by the group algebra `k[Γ^ab]`. -/
noncomputable def unitsCorep (k : CommRingCat.{u}) (Γ : Type u) [Group Γ] :
    (representations Γ (unitsFunctor k)).CorepresentableBy
      (CommAlgCat.of k (MonoidAlgebra k (Abelianization Γ))) where
  homEquiv {A} :=
    { toFun := fun φ => (((MonoidAlgebra.lift k A (Abelianization Γ)).symm φ.hom).toHomUnits).comp
        Abelianization.of
      invFun := fun ρ => CommAlgCat.ofHom (MonoidAlgebra.lift k A (Abelianization Γ)
        ((Units.coeHom A).comp (Abelianization.lift (show Γ →* Aˣ from ρ))))
      left_inv := fun φ => by
        refine CommAlgCat.hom_ext (MonoidAlgebra.algHom_ext (fun m => ?_) ?_)
        · obtain ⟨γ, rfl⟩ : ∃ γ, Abelianization.of γ = m := QuotientGroup.mk_surjective m
          simp [Abelianization.lift_apply_of]
        · ext
      right_inv := fun ρ => MonoidHom.ext fun γ => Units.ext (by
        simp only [MonoidHom.comp_apply, CommAlgCat.hom_ofHom, Equiv.symm_apply_apply]; rfl) }
  homEquiv_comp g φ := MonoidHom.ext fun γ => Units.ext rfl

/-- The projection `S × F → S`. -/
def prodProj (S F : TopCat.{0}) : TopCat.of (S × F) ⟶ S :=
  TopCat.ofHom ⟨Prod.fst, continuous_fst⟩

/-- The section `s ↦ (s, y)` of the projection. -/
def prodSection (S F : TopCat.{0}) (y : F) : S ⟶ TopCat.of (S × F) :=
  TopCat.ofHom ⟨fun s => (s, y), by fun_prop⟩

/-- Conjugating by the constant path after the identity map is the identity of `π₁(Y, x)`. -/
theorem conj_refl_map_id {Y : Type} [TopologicalSpace Y] (x : Y) (δ : FundamentalGroup Y x) :
    FundamentalGroup.fundamentalGroupMulEquivOfPath (Path.refl x).symm
      (FundamentalGroup.map (ContinuousMap.id Y) x δ) = δ := by
  have h1 : (Groupoid.isoEquivHom (FundamentalGroupoid.mk x) (FundamentalGroupoid.mk x)).symm
      ⟦(Path.refl x).symm⟧ = Iso.refl _ := by
    ext; simp [Path.refl_symm]; rfl
  rw [FundamentalGroup.fundamentalGroupMulEquivOfPath, h1]
  change 𝟙 _ ≫ (FundamentalGroupoid.map (ContinuousMap.id Y)).map δ ≫ 𝟙 _ = δ
  rw [Category.id_comp, Category.comp_id]
  induction δ using Quotient.inductionOn with
  | h p => exact congrArg (fun q : Path x x => (⟦q⟧ : FundamentalGroup Y x)) (Path.map_id p)

/-- The outer monodromy of the product fibration: trivial, each loop `γ` lifting to
`(s, (t, y)) ↦ (γ s, y)`. -/
noncomputable def prodFiberMonodromy (S F : TopCat.{0}) (t : S)
    (x : {e : TopCat.of (S × F) // prodProj S F e = t}) :
    TopCat.FiberMonodromy (prodProj S F) t x where
  toHom := 1
  isTransport γ := by
    refine ⟨⟨fun p => (γ p.1, p.2.1.2), by fun_prop⟩, ContinuousMap.id _, Path.refl _,
      1, fun _ _ => rfl, fun z => ?_, fun z => ?_, fun δ => ?_, ?_⟩
    · obtain ⟨⟨a, b⟩, h⟩ := z
      simp only [ContinuousMap.coe_mk, Path.source]
      exact Prod.ext h.symm rfl
    · obtain ⟨⟨a, b⟩, h⟩ := z
      simp only [ContinuousMap.coe_mk, ContinuousMap.id_apply, Path.target]
      exact Prod.ext h rfl
    · exact (conj_refl_map_id x δ).symm
    · exact QuotientGroup.mk_one _

/-- The relative Betti representation space of the product fibration `S × F → S` with section
`s ↦ (s, y)`: the monodromy on `π₁(F)` is trivial. -/
noncomputable def prodRelativeBettiRepresentationSpace (S F : TopCat.{0}) (y : F) (t : S) :
    RelativeBettiRepresentationSpace (prodProj S F) (prodSection S F y) (fun _ => rfl) t where
  lift := 1
  isTransport γ := by
    refine ⟨⟨fun p => (γ p.1, p.2.1.2), by fun_prop⟩, ContinuousMap.id _, rfl,
      fun _ _ => rfl, fun z => ?_, fun z => ?_, fun _ => rfl, fun δ => ?_⟩
    · obtain ⟨⟨a, b⟩, h⟩ := z
      simp only [ContinuousMap.coe_mk, Path.source]
      exact Prod.ext h.symm rfl
    · obtain ⟨⟨a, b⟩, h⟩ := z
      simp only [ContinuousMap.coe_mk, ContinuousMap.id_apply, Path.target]
      exact Prod.ext h rfl
    · exact (conj_refl_map_id _ δ).symm

/-- An automorphism whose outer class is trivial is inner. -/
theorem exists_conj_of_mk_eq_one {Γ : Type u} [Group Γ] {ψ : MulAut Γ}
    (h : (QuotientGroup.mk ψ : OuterAut Γ) = 1) : ∃ c, MulAut.conj c = ψ := by
  have : (MulAut.conj : Γ →* MulAut Γ).range.Normal := ⟨fun _ ⟨c, hc⟩ φ => ⟨φ c, by
    rw [← hc]
    ext δ
    simp [MulAut.mul_apply]⟩⟩
  rw [QuotientGroup.eq_one_iff, ← MonoidHom.coe_range,
    Subgroup.normalClosure_eq_self] at h
  exact h

/-- The relative Betti moduli space of the product fibration `S × F → S`, for any corepresented
representation scheme of the fibre: `π₁(S)` acts trivially. -/
noncomputable def prodRelativeBettiModuliSpace {k : CommRingCat.{0}}
    {G : CommAlgCat.{0} k ⥤ GrpCat.{0}}
    (S F : TopCat.{0}) (t : S) (x : {e : TopCat.of (S × F) // prodProj S F e = t})
    {R : CommAlgCat.{0} k}
    (e : (representations (FundamentalGroup {z : TopCat.of (S × F) // prodProj S F z = t} x)
      G).CorepresentableBy R) :
    RelativeBettiModuliSpace (prodProj S F) t x e where
  monodromy := prodFiberMonodromy S F t x
  action := 1
  action_spec γ ψ hψ h A φ := by
    obtain ⟨c, rfl⟩ := exists_conj_of_mk_eq_one hψ
    have hh := h.2
    simp only [conjInvariants, Algebra.mem_iInf, AlgHom.mem_equalizer] at hh
    let ρ : FundamentalGroup _ x →* G.obj A := e.homEquiv φ
    have hc : ρ.comp (MulAut.conj c).toMonoidHom = (conjAction _ G).smul A (ρ c) ρ :=
      MonoidHom.ext fun δ => by
        show ρ (c * δ * c⁻¹) = ρ c * ρ δ * (ρ c)⁻¹
        rw [map_mul, map_mul, map_inv]
    rw [hc]
    exact hh A _ φ

/-- The circle `S¹ ⊆ ℂ` as a topological space. -/
noncomputable def circle : TopCat.{0} := TopCat.of Circle

/-- The base point `(1, 1)` of the fibre of the torus `S¹ × S¹ → S¹` over `1`. -/
noncomputable def torusPoint :
    {z : TopCat.of (circle × circle) // prodProj circle circle z = (1 : Circle)} :=
  ⟨((1 : Circle), (1 : Circle)), rfl⟩

/-- `R_B(T²/S¹, ξ)` for the torus `S¹ × S¹ → S¹` with section `s ↦ (s, 1)`, at `1`.
The trivial circle bundle over the circle: the monodromy on `π₁(S¹)` is the identity.
See more: Simpson, Moduli II, pp. 56–57, §9.
Catalogue: rt-def-betti-representation-space-r-b-hom. -/
noncomputable def torusRelativeBettiRepresentationSpace :
    RelativeBettiRepresentationSpace (prodProj circle circle)
      (prodSection circle circle (1 : Circle)) (fun _ => rfl) (1 : Circle) :=
  prodRelativeBettiRepresentationSpace circle circle (1 : Circle) (1 : Circle)

/-- `M_B(T²/S¹, 𝔾_m)` for the torus `S¹ × S¹ → S¹` over `ℂ`: the representation scheme of the
fibre `S¹` for `G = 𝔾_m = GL_1` is `Spec ℂ[π₁(S¹)^ab]`, with trivial `π₁(S¹)`-action.
See more: simpson-moduli-ii, p. 14, prose (§6).
Catalogue: rt-def-relative-betti-moduli-space-m-b. -/
noncomputable def torusRelativeBettiModuliSpace :
    RelativeBettiModuliSpace (prodProj circle circle) (1 : Circle) torusPoint
      (unitsCorep (CommRingCat.of ℂ) (FundamentalGroup
        {z : TopCat.of (circle × circle) // prodProj circle circle z = (1 : Circle)}
        torusPoint)) :=
  prodRelativeBettiModuliSpace circle circle (1 : Circle) torusPoint _

/-- The rank-one local system on the circle with monodromy `-1` (the Möbius local system): the
object `(ℂ, n ↦ (-1)ⁿ)` of `Ch_{𝔾_m}(ℤ)`.
See more: glc-i-construction-functor, §0.2.3, unnumbered.
Catalogue: rt-def-character-stack-betti-local-systems-stack. -/
noncomputable def mobiusLocalSystem :
    CharacterStack (Multiplicative ℤ) (unitsFunctor (CommRingCat.of ℂ)) :=
  ⟨CommAlgCat.of ℂ ℂ, zpowersHom ℂˣ (-1)⟩

/-- The automorphism of the Möbius local system by the scalar `-1 ∈ 𝔾_m(ℂ)`.
See more: glc-i-construction-functor, §0.2.3, unnumbered.
Catalogue: rt-def-character-stack-betti-local-systems-stack. -/
noncomputable def mobiusNegAut : CharacterStack.Hom mobiusLocalSystem mobiusLocalSystem where
  base := 𝟙 _
  conj := (-1 : ℂˣ)
  conj_spec γ := by
    exact (Commute.neg_one_left (_ : ℂˣ)).eq

end RT.Witnesses.AlgebraicGeometry.CharacterVariety.Betti
