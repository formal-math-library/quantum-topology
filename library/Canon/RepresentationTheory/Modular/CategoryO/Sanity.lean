import Canon.RepresentationTheory.Modular.CategoryO
import Mathlib.CategoryTheory.Monoidal.CoherenceLemmas
import Mathlib.Algebra.Category.ModuleCat.Biproducts
import Mathlib.Algebra.Category.ModuleCat.Ext.HasExt

open CategoryTheory Limits MonoidalCategory
open scoped TensorProduct
universe w

namespace CategoryTheory.Abelian

variable {C : Type*} [Category C] [Preadditive C] [HasFiniteBiproducts C]
  {D₀ : Type*} [Category D₀] [Preadditive D₀] [HasFiniteBiproducts D₀]
  {B X : Type*} {D : B → Type*} [∀ β, Category (D β)] [∀ β, Abelian (D β)]
  [∀ β, HasFiniteBiproducts (D β)] [∀ β, HasExt.{w} (D β)] {Ω : Set X} {base₀ : C ⥤ D₀}
  {Z₀ : X → D₀} {base : ∀ β, C ⥤ D β} {Z : ∀ β, X → D β}

/-- Degenerate case: a special projective with `I = ∅` has `Q^∅ = 0`. -/
theorem SpecialProjective.isZero_obj_of_support_eq_empty {up : B → X → X}
    {e : ∀ β μ, Ext.{w} (Z β μ) (Z β (up β μ)) 1} (P : SpecialProjective Ω base₀ Z₀ base Z up e)
    (h : P.support = ∅) : IsZero (base₀.obj P.obj) := by
  refine IsZero.of_iso ?_ P.iso
  rw [IsZero.iff_id_eq_zero]
  refine biproduct.hom_ext _ _ fun j => ?_
  exact absurd j.2 (Finset.eq_empty_iff_forall_notMem.1 h _)

/-- `I(β)` may be a proper subset of `I` (AJS §19.1, the rank-one subgeneric case; weights
`false = μ`, `true = β↑μ`): if `Q^∅ ≅ Z^∅(μ) ⊕ Z^∅(β↑μ)` and each `Q^β` is the middle term of an
extension `0 → Z^β(β↑μ) → Q^β → Z^β(μ) → 0` of class `e_β(μ)`, then `Q` is special with
`I = {μ, β↑μ}` and `I(β) = {μ}`: `Q^β(μ) = Q^β` absorbs `Z^β(β↑μ)`. -/
theorem SpecialProjective.exists_supportAt_ssubset {base₀ : C ⥤ D₀} {Z₀ : Bool → D₀}
    {Z : ∀ β, Bool → D β} (e : ∀ β μ, Ext.{w} (Z β μ) (Z β true) 1) {Q : C}
    (hQ : Projective Q) (i₀ : base₀.obj Q ≅ ⨁ Z₀) (f : ∀ β, Z β true ⟶ (base β).obj Q)
    (g : ∀ β, (base β).obj Q ⟶ Z β false) (hfg : ∀ β, f β ≫ g β = 0)
    (hS : ∀ β, (ShortComplex.mk (f β) (g β) (hfg β)).ShortExact)
    (he : ∀ β, (hS β).extClass = e β false) :
    ∃ P : SpecialProjective Set.univ base₀ Z₀ base Z (fun _ _ => true) e,
      P.support = Finset.univ ∧ ∀ β, P.supportAt β = {false} := by
  let _ : Unique ({false} : Finset Bool) :=
    ⟨⟨⟨false, Finset.mem_singleton_self _⟩⟩, fun x => Subtype.ext (Finset.mem_singleton.1 x.2)⟩
  exact ⟨{ support := Finset.univ
           support_subset := Set.subset_univ _
           obj := Q
           projective := hQ
           iso := i₀ ≪≫ biproduct.whiskerEquiv (f := Z₀)
             (g := fun μ : (Finset.univ : Finset Bool) => Z₀ μ)
             (Equiv.subtypeUnivEquiv Finset.mem_univ).symm fun _ => Iso.refl _
           piece := fun β μ => bif μ then Z β true else (base β).obj Q
           piece_of_eq := fun _ μ h => by
             cases μ
             · exact absurd h (by decide)
             · exact ⟨Iso.refl _⟩
           piece_of_ne := fun β μ h => by
             cases μ
             · exact ⟨f β, g β, hfg β, hS β, he β⟩
             · exact absurd rfl h
           supportAt := fun _ => {false}
           supportAt_subset := fun _ => Finset.subset_univ _
           isoAt := fun β => (biproductUniqueIso
             (fun μ : ({false} : Finset Bool) => bif μ.1 then Z β true else (base β).obj Q)).symm },
    rfl, fun _ => rfl⟩

end CategoryTheory.Abelian

namespace CategoryTheory.Abelian.SpecialProjective

open ZeroObject

private lemma isZero_biproduct_empty {𝒞 X : Type*} [Category 𝒞] [Preadditive 𝒞]
    [HasFiniteBiproducts 𝒞] (F : X → 𝒞) : IsZero (⨁ fun μ : (∅ : Finset X) => F μ) := by
  rw [IsZero.iff_id_eq_zero]
  exact biproduct.hom_ext _ _ fun j => absurd j.2 (Finset.notMem_empty _)

/-- Degenerate witness (not a model of AJS §19.1): one weight and one root,
`C = D₀ = D = ℚ`-modules, `base₀ = 𝟭`, every `Z^∅(μ)`, `Z^β(μ)` and `e_β(μ)` zero, `Ω = ∅`,
`I = I(β) = ∅` and `Q = 0`. -/
noncomputable def degenerate :
    SpecialProjective.{0} (C := ModuleCat.{0} ℚ) (D₀ := ModuleCat.{0} ℚ) (B := PUnit.{1})
      (X := PUnit.{1}) (D := fun _ => ModuleCat.{0} ℚ) (∅ : Set PUnit.{1}) (𝟭 _) (fun _ => 0)
      (fun _ => 𝟭 _) (fun _ _ => 0) (fun _ μ => μ) (fun _ _ => 0) where
  support := ∅
  support_subset := by simp
  obj := 0
  projective := inferInstance
  iso := (isZero_zero _).iso (isZero_biproduct_empty fun _ : PUnit => (0 : ModuleCat ℚ))
  piece := fun _ _ => 0
  piece_of_eq := fun _ _ _ => ⟨Iso.refl _⟩
  piece_of_ne := fun _ _ h => absurd rfl h
  supportAt := fun _ => ∅
  supportAt_subset := fun _ => Finset.empty_subset _
  isoAt := fun _ =>
    (isZero_zero _).iso (isZero_biproduct_empty fun _ : PUnit => (0 : ModuleCat ℚ))

end CategoryTheory.Abelian.SpecialProjective

namespace Representation

variable {k G V : Type*} [CommRing k] [Group G] [AddCommGroup V] [Module k V] {H : Subgroup G}

/-- In `^gV = Representation.conjugate g ρ`, the element `ghg⁻¹` of `^gH` acts as `h` acts on
`V`. -/
theorem conjugate_conj_apply (ρ : Representation k H V) (g : G) (h : H) :
    conjugate g ρ ⟨g * h * g⁻¹, Subgroup.mem_map_of_mem _ h.2⟩ = ρ h := by
  simp only [conjugate, MonoidHom.coe_comp, MulEquiv.coe_toMonoidHom, Function.comp_apply]
  congr 1
  rw [MulEquiv.symm_apply_eq]
  ext
  rfl

/-- Degenerate case `H = G`: `V↑^G_G = 1 ⊗ V`, so `v ↦ 1 ⊗ v` is bijective. -/
theorem indSummand_one_bijective_of_top (ρ : Representation k (⊤ : Subgroup G) V) :
    Function.Bijective (ρ.indSummand 1) := by
  let r : G → (⊤ : Subgroup G) := fun x => ⟨x, Subgroup.mem_top x⟩
  let ψ : IndV (⊤ : Subgroup G).subtype ρ →ₗ[k] V :=
    Coinvariants.lift _ (TensorProduct.lift ((Finsupp.linearCombination k fun x => ρ (r x⁻¹)) ∘ₗ
      (MonoidAlgebra.coeffLinearEquiv k).toLinearMap)) fun h => by
        ext x v
        simp [r, ← Module.End.mul_apply, ← map_mul]
        congr 2
        ext
        simp
  refine Function.bijective_iff_has_inverse.2 ⟨ψ, fun v => ?_, fun x => ?_⟩
  · simp only [indSummand, ψ, r]
    change (Coinvariants.lift _ _ _) (Coinvariants.mk _ _) = v
    simp only [Coinvariants.lift_mk]
    simp
    exact congrArg (fun f => f v) ρ.map_one
  · have : ρ.indSummand 1 ∘ₗ ψ = LinearMap.id := by
      refine IndV.hom_ext _ _ fun x => LinearMap.ext fun v => ?_
      simp only [LinearMap.comp_apply, indSummand, ψ, LinearMap.id_apply, TensorProduct.mk_apply,
        Coinvariants.lift_mk]
      rw [← Coinvariants.mk_self_apply _ (r x⁻¹) (MonoidAlgebra.single x (1 : k) ⊗ₜ v)]
      simp [r, tprod_apply, ofMulAction_single]
    exact congrArg (fun f => f x) this

/-- Webb's computation: `(ghg⁻¹)(g ⊗ v) = g ⊗ hv` in `V↑^G_H`, so `g ⊗ V` is `^gH`-stable and
`v ↦ g ⊗ v` intertwines `^gV` with it. -/
theorem ind_indSummand (ρ : Representation k H V) (g : G) (h : H) (v : V) :
    ind H.subtype ρ (g * h * g⁻¹) (ρ.indSummand g v) = ρ.indSummand g (ρ h v) := by
  have key : (h : G) * (g⁻¹ * (g * h * g⁻¹)⁻¹) = g⁻¹ := by group
  simp only [indSummand]
  rw [ind_mk]
  calc IndV.mk H.subtype ρ (g⁻¹ * (g * h * g⁻¹)⁻¹) v
      = Coinvariants.mk _ (tprod ((leftRegular k G).comp H.subtype) ρ h
          (MonoidAlgebra.single (g⁻¹ * (g * h * g⁻¹)⁻¹) (1 : k) ⊗ₜ v)) := by
        rw [Coinvariants.mk_self_apply]; rfl
    _ = IndV.mk H.subtype ρ g⁻¹ (ρ h v) := by
        rw [tprod_apply, TensorProduct.map_tmul]
        show Coinvariants.mk _ (leftRegular k G (h : G)
          (MonoidAlgebra.single (g⁻¹ * (g * h * g⁻¹)⁻¹) (1 : k)) ⊗ₜ ρ h v) = _
        rw [ofMulAction_single, smul_eq_mul, key]
        rfl

end Representation

namespace CategoryTheory.MonoidalCategory

variable {k A C : Type*} [CommRing k] [Ring A] [Algebra k A] [Category C] [MonoidalCategory C]
  [Preadditive C] [Linear k C] (box : A →ₐ[k] End (𝟙_ C))

/-- A left box on the empty diagram is the box itself: `p · id_𝟙 = box p`. -/
theorem leftBoxSMul_id_unit (p : A) : leftBoxSMul box p (𝟙 (𝟙_ C)) = box p := by
  simp [leftBoxSMul, unitors_equal, unitors_inv_equal]

/-- Left boxes sit in the leftmost region: `p · id_{X⊗Y} = (p · id_X) ⊗ id_Y`. -/
theorem leftBoxSMul_tensor (p : A) (X Y : C) :
    leftBoxSMul box p (𝟙 (X ⊗ Y)) = leftBoxSMul box p (𝟙 X) ▷ Y := by
  simp [leftBoxSMul]

/-- Right boxes sit in the rightmost region: `id_{X⊗Y} · p = id_X ⊗ (id_Y · p)`. -/
theorem rightBoxSMul_tensor (p : A) (X Y : C) :
    rightBoxSMul box p (𝟙 (X ⊗ Y)) = X ◁ rightBoxSMul box p (𝟙 Y) := by
  simp [rightBoxSMul]

end CategoryTheory.MonoidalCategory

namespace SymmetricAlgebra.RightMonodromyAction

/-- The `ℤ²`-grading of `ℤ² →₀ ℚ` with `M^{(i,j)} = ℚ·e_{(i,j)}`. -/
abbrev bigrading (i : ℤ × ℤ) : Submodule ℚ (ℤ × ℤ →₀ ℚ) := Finsupp.supported ℚ ℚ {i}

/-- The action of `Sym(ℚ)` on `ℤ² →₀ ℚ` in which `v` acts as `v` times the shift by `δ`. -/
noncomputable def shiftAct (δ : ℤ × ℤ) :
    SymmetricAlgebra ℚ ℚ →ₐ[ℚ] Module.End ℚ (ℤ × ℤ →₀ ℚ) :=
  (Polynomial.aeval (Finsupp.lmapDomain ℚ ℚ (· + δ))).comp
    (SymmetricAlgebra.lift (LinearMap.toSpanSingleton ℚ (Polynomial ℚ) Polynomial.X))

private lemma shiftAct_ι (δ : ℤ × ℤ) (v : ℚ) :
    shiftAct δ (SymmetricAlgebra.ι ℚ ℚ v) = v • Finsupp.lmapDomain ℚ ℚ (· + δ) := by
  simp [shiftAct, SymmetricAlgebra.lift_ι_apply]

/-- Lowering the second degree by 2 is a right monodromy action (`V` in bidegree `(0, -2)`). -/
theorem exists_act_eq_shiftAct :
    ∃ P : RightMonodromyAction ℚ ℚ bigrading, P.act = shiftAct (0, -2) := by
  refine ⟨⟨shiftAct (0, -2), fun v i m hm => ?_⟩, rfl⟩
  have h := Finsupp.lmapDomain_supported (M := ℚ) (R := ℚ) (· + ((0 : ℤ), (-2 : ℤ)))
    ({i} : Set (ℤ × ℤ))
  rw [Set.image_singleton] at h
  rw [shiftAct_ι]
  refine Submodule.smul_mem _ _ ?_
  show _ ∈ Finsupp.supported ℚ ℚ {i + ((0 : ℤ), (-2 : ℤ))}
  rw [← h]
  exact Submodule.mem_map_of_mem hm

/-- Raising the second degree by 2 is not a right monodromy action (sign of the bidegree). -/
theorem act_ne_shiftAct_raise (P : RightMonodromyAction ℚ ℚ bigrading) :
    P.act ≠ shiftAct (0, 2) := by
  intro hP
  have h := P.map_mem 1 (0, 0) (Finsupp.single (0, 0) 1)
    (Finsupp.single_mem_supported ℚ 1 (Set.mem_singleton _))
  rw [hP, shiftAct_ι, one_smul, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single,
    Finsupp.mem_supported, Finsupp.support_single _ one_ne_zero] at h
  norm_num at h

/-- Degenerate witness (not AMRW's `Hom‾_FM(F, G)`): `Sym(0)` acting on the zero module through
its augmentation, every graded piece the whole module. -/
noncomputable def degenerate :
    RightMonodromyAction ℚ PUnit.{1} (M := PUnit.{1}) (fun _ => ⊤) where
  act := (Algebra.ofId ℚ _).comp (SymmetricAlgebra.lift 0)
  map_mem _ _ _ _ := Submodule.mem_top

end SymmetricAlgebra.RightMonodromyAction

namespace CategoryTheory

/-- `T_w` for `w = (true, false)` under the identity functor is `T̃_w`, not `T̃` of the reversed
word. -/
theorem leftMonodromicTilting_id_apply :
    leftMonodromicTilting (𝟭 (Discrete (List Bool))) Discrete.mk [true, false] =
      ⟨[true, false]⟩ := rfl

/-- `T_w` depends on the expression, not on the Weyl group element: `T_{ss} ≠ T_∅`. -/
theorem leftMonodromicTilting_ne :
    leftMonodromicTilting (𝟭 (Discrete (List Bool))) Discrete.mk [true, true] ≠
      leftMonodromicTilting (𝟭 (Discrete (List Bool))) Discrete.mk [] := by
  simp [leftMonodromicTilting]

end CategoryTheory

