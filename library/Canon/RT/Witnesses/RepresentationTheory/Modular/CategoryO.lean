import Canon.RepresentationTheory.Modular.CategoryO
import Mathlib.Algebra.Category.ModuleCat.Adjunctions
import Mathlib.Algebra.Category.ModuleCat.Biproducts
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.Algebra.Category.ModuleCat.Ext.HasExt
import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExactSequences
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.CategoryTheory.Adjunction.Unique

open CategoryTheory Limits ChangeOfRings

namespace RT.Witnesses.RepresentationTheory.Modular.CategoryO

/-- The structure algebra `{(a, b) ∈ ℤ² | a ≡ b mod 2}` of a subgeneric `A₁` block. -/
def structureRing : Subring (ℤ × ℤ) where
  carrier := {x | 2 ∣ x.1 - x.2}
  mul_mem' {x y} hx hy := by
    have : x.1 * y.1 - x.2 * y.2 = x.1 * (y.1 - y.2) + y.2 * (x.1 - x.2) := by ring
    simp only [Set.mem_ofPred_eq, Prod.fst_mul, Prod.snd_mul] at *
    rw [this]
    exact dvd_add (dvd_mul_of_dvd_right hy _) (dvd_mul_of_dvd_right hx _)
  one_mem' := by simp
  add_mem' {x y} hx hy := by
    have : x.1 + y.1 - (x.2 + y.2) = (x.1 - x.2) + (y.1 - y.2) := by ring
    simp only [Set.mem_ofPred_eq, Prod.fst_add, Prod.snd_add] at *
    rw [this]
    exact dvd_add hx hy
  zero_mem' := by simp
  neg_mem' {x} hx := by
    have : -x.1 - -x.2 = -(x.1 - x.2) := by ring
    simp only [Set.mem_ofPred_eq, Prod.fst_neg, Prod.snd_neg] at *
    rw [this]
    exact (dvd_neg).2 hx

/-- The ring `𝒵 = {(a, b) ∈ ℤ² | a ≡ b mod 2}`. -/
abbrev StructureAlg : Type := ↥structureRing

/-- The projection `𝒵 → A` at a weight: first coordinate at `μ`, second at `β↑μ`. -/
def proj (μ : Bool) : StructureAlg →+* ℤ :=
  (if μ then RingHom.snd ℤ ℤ else RingHom.fst ℤ ℤ).comp structureRing.subtype

/-- The underlying group `A = ℤ` of the deformed Verma `Z^β(μ)`. -/
def VermaCarrier (_ : Bool) : Type := ℤ

instance (μ : Bool) : AddCommGroup (VermaCarrier μ) := inferInstanceAs (AddCommGroup ℤ)

/-- An element of `A` as an element of `Z^β(μ)`. -/
def ofInt (μ : Bool) : ℤ → VermaCarrier μ := id

/-- An element of `Z^β(μ)` as an element of `A`. -/
def toInt (μ : Bool) : VermaCarrier μ → ℤ := id

/-- `𝒵` acts on `Z^β(μ)` through `proj μ`. -/
instance (μ : Bool) : Module StructureAlg (VermaCarrier μ) := Module.compHom ℤ (proj μ)

/-- The deformed Verma `Z^β(μ)`: the ring `A = ℤ` with `𝒵` acting through `proj μ`. -/
abbrev verma (μ : Bool) : ModuleCat.{0} StructureAlg := ModuleCat.of StructureAlg (VermaCarrier μ)

/-- The projective `Q = 𝒵` of the block. -/
abbrev projectiveQ : ModuleCat.{0} StructureAlg := ModuleCat.of StructureAlg StructureAlg

/-- The inclusion `Z^β(β↑μ) → Q`, `b ↦ (0, 2b)`. -/
noncomputable def inc : verma true ⟶ projectiveQ :=
  ModuleCat.ofHom
    { toFun := fun b => ⟨(0, 2 * toInt true b), by simp [structureRing]⟩
      map_add' := fun b c => Subtype.ext (Prod.ext (by simp)
        (by change 2 * (toInt true b + toInt true c) = _; simp [mul_add]))
      map_smul' := fun r b => by
        apply Subtype.ext
        apply Prod.ext
        · simp
        · change 2 * ((proj true r) * toInt true b) = r.1.2 * (2 * toInt true b)
          simp only [proj, if_true, RingHom.coe_comp, Function.comp_apply, Subring.coe_subtype]
          change 2 * (r.1.2 * toInt true b) = r.1.2 * (2 * toInt true b)
          ring }

/-- The projection `Q → Z^β(μ)`, `(a, b) ↦ a`. -/
noncomputable def pr : projectiveQ ⟶ verma false :=
  ModuleCat.ofHom
    { toFun := fun x => ofInt false x.1.1
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

lemma inc_pr : inc ≫ pr = 0 :=
  ModuleCat.hom_ext (LinearMap.ext fun _ => rfl)

/-- The extension `0 → Z^β(β↑μ) → Q → Z^β(μ) → 0`. -/
noncomputable def sesQ : ShortComplex (ModuleCat.{0} StructureAlg) :=
  ShortComplex.mk inc pr inc_pr

lemma sesQ_shortExact : sesQ.ShortExact where
  exact := by
    rw [ShortComplex.moduleCat_exact_iff]
    intro x hx
    obtain ⟨⟨a, b⟩, hab⟩ := x
    have ha : a = 0 := by change a = 0 at hx; exact hx
    subst ha
    obtain ⟨c, hc⟩ : 2 ∣ b := by simpa [structureRing] using hab
    subst hc
    exact ⟨ofInt true c, rfl⟩
  mono_f := by
    rw [ModuleCat.mono_iff_injective]
    intro b c h
    have := congrArg (fun x : StructureAlg => x.1.2) h
    change (2 : ℤ) * toInt true b = 2 * toInt true c at this
    exact mul_right_injective₀ (two_ne_zero (α := ℤ)) this
  epi_g := by
    rw [ModuleCat.epi_iff_surjective]
    intro a
    exact ⟨⟨(toInt false a, toInt false a), by simp [structureRing]⟩, rfl⟩

/-- The class `e_β(μ) ∈ Ext¹(Z^β(μ), Z^β(β↑μ))` of `Q`, and `0` at the weight `β↑μ` itself. -/
noncomputable def extClassAt : ∀ μ : Bool, Abelian.Ext.{0} (verma μ) (verma true) 1
  | false => sesQ_shortExact.extClass
  | true => 0

/-- `Q^β(μ)`: `Q` at `μ`, and `Z^β(β↑μ)` at `β↑μ` (where `β↑(β↑μ) = β↑μ`). -/
noncomputable def pieceAt : Bool → ModuleCat.{0} StructureAlg
  | false => projectiveQ
  | true => verma true

/-- `Q` does not split: `Z^β(μ) → Q → Z^β(μ)` is never the identity. -/
theorem not_exists_section : ¬ ∃ s : verma false ⟶ projectiveQ, s ≫ pr = 𝟙 _ := by
  rintro ⟨s, hs⟩
  have h1 : (s.hom (ofInt false 1)).1.1 = 1 :=
    congrArg (fun f : verma false ⟶ verma false => toInt false (f.hom (ofInt false 1))) hs
  let r : StructureAlg := ⟨(2, 0), by simp [structureRing]⟩
  have hr := s.hom.map_smul r (ofInt false 1)
  have h2 : r • ofInt false 1 = ofInt false 1 + ofInt false 1 := by
    change (proj false r) * 1 = 1 + 1
    simp [proj, r]
  rw [h2, map_add] at hr
  have h3 := congrArg (fun x : StructureAlg => x.1.2) hr
  simp only [Subring.coe_add, Prod.snd_add, smul_eq_mul, Subring.coe_mul, Prod.snd_mul, r,
    zero_mul] at h3
  have h4 : (s.hom (ofInt false 1)).1.2 = 0 := by omega
  have h5 := (s.hom (ofInt false 1)).2
  simp only [structureRing, Subring.mem_mk, Subsemiring.mem_mk, Submonoid.mem_mk,
    Subsemigroup.mem_mk, Set.mem_ofPred_eq, h1, h4] at h5
  omega

/-- The class `e_β(μ)` of `Q` is non-zero. -/
theorem extClass_ne_zero : sesQ_shortExact.extClass ≠ 0 := by
  intro h
  obtain ⟨x, hx⟩ := Abelian.Ext.covariant_sequence_exact₃ (verma false) sesQ_shortExact
    (Abelian.Ext.mk₀ (𝟙 (verma false))) (zero_add 1) (by simp [h])
  rw [← Abelian.Ext.mk₀_homEquiv₀_apply x, Abelian.Ext.mk₀_comp_mk₀] at hx
  exact not_exists_section ⟨_, (Abelian.Ext.mk₀_bijective _ _).1 hx⟩

/-- The generic structure algebra `𝒵 ⊗_A A^∅ = ℚ × ℚ` (`A^∅ = Frac A = ℚ`). -/
abbrev GenericAlg : Type := ℚ × ℚ

/-- The map `𝒵 → 𝒵 ⊗_A A^∅ = ℚ × ℚ`. -/
def toGeneric : StructureAlg →+* GenericAlg :=
  (RingHom.prodMap (Int.castRingHom ℚ) (Int.castRingHom ℚ)).comp structureRing.subtype

/-- The generic base change `M ↦ M^∅ = M ⊗_A A^∅`, extension of scalars along `𝒵 → ℚ × ℚ`. -/
noncomputable abbrev genericBase : ModuleCat.{0} StructureAlg ⥤ ModuleCat.{0} GenericAlg :=
  ModuleCat.extendScalars toGeneric

/-- The projection `ℚ × ℚ → ℚ` at a weight: first coordinate at `μ`, second at `β↑μ`. -/
def genericProj (μ : Bool) : GenericAlg →+* ℚ :=
  if μ then RingHom.snd ℚ ℚ else RingHom.fst ℚ ℚ

/-- The underlying group `A^∅ = ℚ` of the generic Verma `Z^∅(μ)`. -/
def GenericVermaCarrier (_ : Bool) : Type := ℚ

instance (μ : Bool) : AddCommGroup (GenericVermaCarrier μ) := inferInstanceAs (AddCommGroup ℚ)

/-- `ℚ × ℚ` acts on `Z^∅(μ)` through `genericProj μ`. -/
instance (μ : Bool) : Module GenericAlg (GenericVermaCarrier μ) :=
  Module.compHom ℚ (genericProj μ)

/-- The generic Verma `Z^∅(μ) = Z^β(μ) ⊗_A A^∅`: `ℚ` with `ℚ × ℚ` acting through
`genericProj μ`. -/
abbrev genericVerma (μ : Bool) : ModuleCat.{0} GenericAlg :=
  ModuleCat.of GenericAlg (GenericVermaCarrier μ)

/-- Forgetting through `restrictScalars` is forgetting. -/
noncomputable def restrictForgetIso :
    ModuleCat.restrictScalars.{0} toGeneric ⋙ forget (ModuleCat StructureAlg) ≅
      forget (ModuleCat GenericAlg) :=
  NatIso.ofComponents (fun _ => Iso.refl _) fun _ => rfl

/-- `Q^∅ = (ℚ × ℚ) ⊗_𝒵 𝒵 ≅ ℚ × ℚ`: both are the free `ℚ × ℚ`-module on one generator, by
uniqueness of left adjoints (`free ⋙ base₀ ⊣ restrict ⋙ forget = forget`). -/
noncomputable def genericBaseIso :
    genericBase.obj projectiveQ ≅ ModuleCat.of GenericAlg GenericAlg :=
  genericBase.mapIso
      (Finsupp.uniqueLinearEquiv StructureAlg StructureAlg PUnit.unit).toModuleIso.symm ≪≫
    (Adjunction.leftAdjointUniq (((ModuleCat.adj StructureAlg).comp
      (ModuleCat.extendRestrictScalarsAdj toGeneric)).ofNatIsoRight restrictForgetIso)
      (ModuleCat.adj GenericAlg)).app PUnit ≪≫
    (Finsupp.uniqueLinearEquiv GenericAlg GenericAlg PUnit.unit).toModuleIso

/-- `ℚ × ℚ ≅ Z^∅(μ) × Z^∅(β↑μ)`. -/
noncomputable def genericSplit : ModuleCat.of GenericAlg GenericAlg ≅
    ModuleCat.of GenericAlg (∀ μ : Bool, GenericVermaCarrier μ) :=
  LinearEquiv.toModuleIso
    { toFun := fun x μ => (genericProj μ x : ℚ)
      invFun := fun y => ((y false : ℚ), (y true : ℚ))
      map_add' := fun x y => by funext μ; exact map_add (genericProj μ) x y
      map_smul' := fun r x => by funext μ; exact map_mul (genericProj μ) r x
      left_inv := fun _ => rfl
      right_inv := fun y => by funext μ; cases μ <;> rfl }

instance : Unique (({false} : Finset Bool) : Set Bool) :=
  ⟨⟨⟨false, Finset.mem_singleton_self _⟩⟩, fun x => Subtype.ext (Finset.mem_singleton.1 x.2)⟩

/-- Equation (1) of AJS §19.1 for `Q = 𝒵`: `Q^∅ ≅ ⊕_{μ ∈ I} Z^∅(μ)` with `I = {μ, β↑μ}` (all
of `Bool`). -/
noncomputable def genericDecomposition :
    genericBase.obj projectiveQ ≅ ⨁ fun μ : (Finset.univ : Finset Bool) => genericVerma μ :=
  genericBaseIso ≪≫ genericSplit ≪≫ (ModuleCat.biproductIsoPi genericVerma).symm ≪≫
    biproduct.whiskerEquiv (f := genericVerma)
      (g := fun μ : (Finset.univ : Finset Bool) => genericVerma μ)
      (Equiv.subtypeUnivEquiv Finset.mem_univ).symm fun _ => Iso.refl _

/-- The special projective `Q = 𝒵` of a subgeneric `A₁` block over `A = ℤ`, `h_β = 2` (AJS §19.1,
the rank-one case): `I = {μ, β↑μ}` with `Q^∅ ≅ Z^∅(μ) ⊕ Z^∅(β↑μ)` (`genericDecomposition`), and
`I(β) = {μ}` with `Q^β = Q^β(μ) = Q` the non-split extension of `Z^β(μ)` by `Z^β(β↑μ)`
(`extClass_ne_zero`): `Q^β(μ)` absorbs `Z^β(β↑μ)`, so `I(β) ⊊ I`. -/
noncomputable def subgenericA1 :
    CategoryTheory.Abelian.SpecialProjective.{0} (C := ModuleCat.{0} StructureAlg)
      (D₀ := ModuleCat.{0} GenericAlg) (B := PUnit.{1}) (X := Bool)
      (D := fun _ => ModuleCat.{0} StructureAlg) (Set.univ : Set Bool) genericBase genericVerma
      (fun _ => 𝟭 _) (fun _ => verma) (fun _ _ => true) (fun _ => extClassAt) where
  support := Finset.univ
  support_subset := Set.subset_univ _
  obj := projectiveQ
  projective := inferInstance
  iso := genericDecomposition
  piece := fun _ => pieceAt
  piece_of_eq := fun _ μ h => by
    cases μ
    · exact absurd h (by decide)
    · exact ⟨Iso.refl _⟩
  piece_of_ne := fun _ μ h => by
    cases μ
    · exact ⟨inc, pr, inc_pr, sesQ_shortExact, rfl⟩
    · exact absurd rfl h
  supportAt := fun _ => {false}
  supportAt_subset := fun _ => Finset.subset_univ _
  isoAt := fun _ => (biproductUniqueIso (fun μ : ({false} : Finset Bool) => pieceAt μ)).symm

/-- In `subgenericA1`, `I(β) = {μ}` is a proper subset of `I = {μ, β↑μ}`. -/
theorem subgenericA1_supportAt_ssubset (β : PUnit.{1}) :
    subgenericA1.supportAt β ⊂ subgenericA1.support :=
  Finset.ssubset_iff_subset_ne.2 ⟨Finset.subset_univ _, fun h => by
    have : true ∈ subgenericA1.supportAt β := h ▸ Finset.mem_univ true
    exact Bool.noConfusion (Finset.mem_singleton.1 this)⟩

/-- The span `V ⊆ Sym(V)` of the generators, for `V = ℚ²` (the characters of a rank-two torus). -/
abbrev generators : Submodule ℚ (SymmetricAlgebra ℚ (Fin 2 → ℚ)) :=
  LinearMap.range (SymmetricAlgebra.ι ℚ (Fin 2 → ℚ))

/-- The `ℤ²`-grading of `R^∨ = Sym(V)` with `V` in bidegree `(0, -2)`: `Sym^n(V) = V^n` sits in
bidegree `(0, -2n)`, and every other bidegree is `0`. -/
noncomputable def regularGrading (i : ℤ × ℤ) : Submodule ℚ (SymmetricAlgebra ℚ (Fin 2 → ℚ)) :=
  if i.1 = 0 ∧ i.2 ≤ 0 ∧ 2 ∣ i.2 then generators ^ (-i.2 / 2).toNat else ⊥

/-- The regular right monodromy action: `R^∨ = Sym(V)`, `V = ℚ²`, acting on itself by
multiplication, bigraded with `V` in bidegree `(0, -2)` — the form AMRW's right monodromy action
takes on `Hom‾_FM(T̃_∅, T̃_∅) ≅ R^∨` for a torus (AMRW §2.3); here `R^∨` is built directly, not
from free-monodromic sheaves. -/
noncomputable def regularMonodromy :
    SymmetricAlgebra.RightMonodromyAction ℚ (Fin 2 → ℚ) regularGrading where
  act := Algebra.lmul ℚ _
  map_mem v i m hm := by
    unfold regularGrading at hm ⊢
    split_ifs at hm with h
    · obtain ⟨h1, h2, h3⟩ := h
      have h' : (i + ((0 : ℤ), (-2 : ℤ))).1 = 0 ∧ (i + ((0 : ℤ), (-2 : ℤ))).2 ≤ 0 ∧
          2 ∣ (i + ((0 : ℤ), (-2 : ℤ))).2 := by
        simp only [Prod.fst_add, Prod.snd_add]
        exact ⟨by omega, by omega, by omega⟩
      rw [if_pos h']
      have hn : (-(i + ((0 : ℤ), (-2 : ℤ))).2 / 2).toNat = (-i.2 / 2).toNat + 1 := by
        simp only [Prod.snd_add]
        omega
      rw [hn, pow_succ']
      exact Submodule.mul_mem_mul (LinearMap.mem_range_self _ v) hm
    · rw [Submodule.mem_bot] at hm
      subst hm
      simp

/-- The action is not degenerate: the generator `e₀ ∈ V` acts by a non-zero operator (its image
under the character `V → ℚ`, `x ↦ x 0`, is `1`). -/
theorem regularMonodromy_act_ne_zero :
    regularMonodromy.act (SymmetricAlgebra.ι ℚ (Fin 2 → ℚ) (Pi.single 0 1)) ≠ 0 := by
  intro h
  have h1 : SymmetricAlgebra.ι ℚ (Fin 2 → ℚ) (Pi.single 0 1) * 1 = 0 :=
    congrArg (fun f : Module.End ℚ _ => f 1) h
  rw [mul_one] at h1
  have h2 := congrArg (SymmetricAlgebra.lift (LinearMap.proj (R := ℚ) (φ := fun _ : Fin 2 => ℚ) 0))
    h1
  simp [SymmetricAlgebra.lift_ι_apply] at h2

/-- The grading is not degenerate: `V` itself is the bidegree-`(0, -2)` piece. -/
theorem regularGrading_neg_two : regularGrading (0, -2) = generators := by
  simp [regularGrading]

end RT.Witnesses.RepresentationTheory.Modular.CategoryO

