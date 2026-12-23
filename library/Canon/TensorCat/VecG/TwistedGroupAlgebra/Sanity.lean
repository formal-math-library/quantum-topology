/-
Tests for twisted group algebras and their module categories.
-/
import Canon.CategoryTheory.Monoidal.Fusion.ModuleCategory.Algebra
import Canon.Lemmas.TensorCat.GroupTheoretical.GroupAlgebraModuleCategory
import Canon.Lemmas.TensorCat.GroupTheoretical.TwistedGroupAlgebraLink
import Canon.RingTheory.TwistedGroupAlgebra.Sanity
import Canon.TensorCat.VecG.TwistedGroupAlgebra
import Canon.TensorCat.VecG.TwistedCochain.Sanity
import Mathlib.Tactic.NormNum

/-!
# Tests for `A(L, ψ)` and `M(L, ψ)`

* The algebra: its degrees, the entries of its product and unit, the order of the two arguments,
  and agreement with `TwistedGroupAlgebraObject`.
* The modules: the algebra over itself, the action formulas, the value of `ω` in the associativity
  constraint, a morphism of the underlying objects that is no module map, one simple module when
  `L` is the whole group, and for every `L` the correspondence of the simples with the cosets.
-/

noncomputable section

open CategoryTheory MonoidalCategory MonoidalRightAction Limits
open scoped MonObj

namespace TensorCat

namespace VecG

namespace TwistedGroupAlgebraSanity

open SmallCocycles TwistedCochainSanity

section Algebra

variable {k : Type} [Field k] {G : Type} [Group G] (ω : groupCohomology.mulCocycles₃ G kˣ)
  (L : Subgroup G) [Finite L] (ψ : L → L → kˣ) (hψ : IsTwistedCochain ω L ψ)

/-- The basis vectors of the algebra are the elements of the subgroup, each in its degree. -/
theorem twistedGroupAlgebra_X :
    ∃ e : L ≃ (twistedGroupAlgebra ω L ψ hψ).X.ι,
      ∀ a : L, (twistedGroupAlgebra ω L ψ hψ).X.deg (e a) = (a : G) :=
  ⟨Equiv.refl L, fun _ => rfl⟩

/-- The product `δ_a ⊗ δ_b ⟶ δ_{ab}` is `ψ a b`. -/
theorem mat_mul (a b : L) :
    mat μ[(twistedGroupAlgebra ω L ψ hψ).X] ((a, b) : L × L) (a * b : L) = (ψ a b : k) := by
  show mat (twistedMul ω L ψ) _ _ = _
  rw [mat_twistedMul, if_pos rfl]

/-- The product has no other component. -/
theorem mat_mul_of_ne (a b c : L) (h : a * b ≠ c) :
    mat μ[(twistedGroupAlgebra ω L ψ hψ).X] ((a, b) : L × L) (c : L) = (0 : k) := by
  show mat (twistedMul ω L ψ) _ _ = _
  rw [mat_twistedMul, if_neg h]

/-- The unit is `δ_1` scaled by the inverse of `ψ 1 1`, and by `1` when `ψ` is normalized. -/
theorem mat_one (h1 : ψ 1 1 = 1) :
    mat η[(twistedGroupAlgebra ω L ψ hψ).X] PUnit.unit (1 : L) = (1 : k) := by
  show mat (twistedOne ω L ψ) _ _ = _
  rw [mat_twistedOne, if_pos rfl, h1, inv_one, Units.val_one]

/-- The unit of the algebra of a constant cochain `2` is one half of `δ_1`. -/
theorem mat_one_const :
    mat η[(twistedGroupAlgebra (1 : groupCohomology.mulCocycles₃ (Multiplicative (ZMod 2)) ℚˣ) ⊤
        (fun _ _ => Units.mk0 2 two_ne_zero) (isTwistedCochain_const ⊤ _)).X]
      PUnit.unit (1 : (⊤ : Subgroup (Multiplicative (ZMod 2)))) = (1 / 2 : ℚ) := by
  show mat (twistedOne _ _ _) _ _ = _
  rw [mat_twistedOne, if_pos rfl]
  norm_num

/-- The order of the arguments: the product of `δ_x` and `δ_{x^2}` is `2`, in the other order
it is `1`. -/
theorem mat_mul_lopsided :
    mat μ[(twistedGroupAlgebra boundary₃ ⊤ lopsidedTop isTwistedCochain_lopsidedTop).X]
        ((⟨gen₃, trivial⟩, ⟨gen₃ * gen₃, trivial⟩) : (⊤ : Subgroup (Multiplicative (ZMod 3))) × _)
        (⟨gen₃, trivial⟩ * ⟨gen₃ * gen₃, trivial⟩ : (⊤ : Subgroup (Multiplicative (ZMod 3)))) =
        (2 : ℚ) ∧
      mat μ[(twistedGroupAlgebra boundary₃ ⊤ lopsidedTop isTwistedCochain_lopsidedTop).X]
        ((⟨gen₃ * gen₃, trivial⟩, ⟨gen₃, trivial⟩) : (⊤ : Subgroup (Multiplicative (ZMod 3))) × _)
        (⟨gen₃ * gen₃, trivial⟩ * ⟨gen₃, trivial⟩ : (⊤ : Subgroup (Multiplicative (ZMod 3)))) =
        (1 : ℚ) := by
  have n2 : gen₃ * gen₃ ≠ gen₃ := by decide
  refine ⟨(mat_mul _ _ _ isTwistedCochain_lopsidedTop _ _).trans ?_,
    (mat_mul _ _ _ isTwistedCochain_lopsidedTop _ _).trans ?_⟩
  · simp [lopsidedTop, lopsided]
  · simp [lopsidedTop, lopsided, n2]

/-- For a nontrivial cocycle the scalars are not those of an algebra associative on the nose:
`(δ_x δ_x) δ_{x^2}` and `δ_x (δ_x δ_{x^2})` have coefficients `1` and `2`, differing by `ω`. -/
theorem mat_mul_lopsided_not_associative :
    let A := twistedGroupAlgebra boundary₃ ⊤ lopsidedTop isTwistedCochain_lopsidedTop
    let x : (⊤ : Subgroup (Multiplicative (ZMod 3))) := ⟨gen₃, trivial⟩
    mat μ[A.X] ((x, x) : _ × _) (x * x) * mat μ[A.X] ((x * x, x * x) : _ × _) (x * x * (x * x)) ≠
      mat μ[A.X] ((x, x * x) : _ × _) (x * (x * x)) *
        mat μ[A.X] ((x, x * (x * x)) : _ × _) (x * (x * (x * x))) := by
  intro A x h
  have n1 : gen₃ ≠ gen₃ * gen₃ := by decide
  have n2 : gen₃ * gen₃ ≠ gen₃ := by decide
  have e2 : gen₃ * (gen₃ * gen₃) = 1 := by decide
  have n3 : (1 : Multiplicative (ZMod 3)) ≠ gen₃ * gen₃ := by decide
  rw [mat_mul _ _ _ isTwistedCochain_lopsidedTop, mat_mul _ _ _ isTwistedCochain_lopsidedTop,
    mat_mul _ _ _ isTwistedCochain_lopsidedTop, mat_mul _ _ _ isTwistedCochain_lopsidedTop] at h
  simp [x, lopsidedTop, lopsided, e2, n1, n2, n3] at h

/-- For the trivial cocycle the product of `A(L, ψ)` has the structure constants of the twisted
group algebra `k L_ψ`. -/
theorem mat_mul_twistedGroupAlgebra_of {k : Type} [Field k] {G : Type} [Group G] (L : Subgroup G)
    [Finite L] (ψ : L → L → kˣ) (hψ : IsTwistedCochain (1 : groupCohomology.mulCocycles₃ G kˣ) L ψ)
    (a b : L) :
    TwistedGroupAlgebra.of ψ a * TwistedGroupAlgebra.of ψ b =
      mat μ[(twistedGroupAlgebra 1 L ψ hψ).X] ((a, b) : L × L) (a * b : L) •
        TwistedGroupAlgebra.of ψ (a * b) := by
  erw [mat_mul (1 : groupCohomology.mulCocycles₃ G kˣ) L ψ hψ a b]
  exact _root_.TwistedGroupAlgebraSanity.of_mul_of ψ a b

/-- The product and unit are those of the library's twisted group algebra on `⊕_{a ∈ L} k δ_a`. -/
theorem mat_eq_twistedGroupAlgebraObject (a b : L) :
    let T : TwistedGroupAlgebraObject k (fun p : G × G × G => ω.1 p.1 p.2.1 p.2.2) :=
      ⟨L, fun p => ψ p.1 p.2, hψ⟩
    mat μ[(twistedGroupAlgebra ω L ψ hψ).X] ((a, b) : L × L) (a * b : L) =
        T.mul (Finsupp.single a 1) (Finsupp.single b 1) (a * b) ∧
      mat η[(twistedGroupAlgebra ω L ψ hψ).X] PUnit.unit (1 : L) = T.one 1 := by
  intro T
  refine ⟨?_, ?_⟩
  · rw [mat_mul]
    simp [T, TwistedGroupAlgebraObject.mul]
  · show mat (twistedOne ω L ψ) _ _ = _
    rw [mat_twistedOne, if_pos rfl]
    simp [T, TwistedGroupAlgebraObject.one]

end Algebra

section Modules

variable {k : Type} [Field k] {G : Type} [Group G] (ω : groupCohomology.mulCocycles₃ G kˣ)
  (L : Subgroup G) [Finite L] (ψ : L → L → kˣ) (hψ : IsTwistedCochain ω L ψ)

/-- The group algebra of the group with two elements as a module over itself. -/
def regular₂ : TwistedModuleCat (1 : groupCohomology.mulCocycles₃ (Multiplicative (ZMod 2)) ℚˣ) ⊤ 1
    (isTwistedCochain_one ⊤) :=
  { X := (twistedGroupAlgebra _ ⊤ 1 (isTwistedCochain_one ⊤)).X, mod := ModObj.regular _ }

/-- The algebra is an object of its category of left modules. -/
theorem exists_regular :
    ∃ N : TwistedModuleCat ω L ψ hψ, N.X = (twistedGroupAlgebra ω L ψ hψ).X :=
  ⟨{ X := (twistedGroupAlgebra ω L ψ hψ).X, mod := ModObj.regular _ }, rfl⟩

/-- The action is the tensor product on the right of the underlying object. -/
theorem actionObj_X (N : TwistedModuleCat ω L ψ hψ) (d : VecG k ω) :
    (N ⊙ᵣ d).X = N.X ⊗ d :=
  rfl

/-- The algebra acts on `N ⊗ d` through the inverse associator and its action on `N`. -/
theorem actionObj_smul (N : TwistedModuleCat ω L ψ hψ) (d : VecG k ω) :
    ModObj.smul (M := (twistedGroupAlgebra ω L ψ hψ).X) (X := (N ⊙ᵣ d).X) =
      (α_ (twistedGroupAlgebra ω L ψ hψ).X N.X d).inv ≫
        ModObj.smul (M := (twistedGroupAlgebra ω L ψ hψ).X) (X := N.X) ▷ d :=
  rfl

/-- Sums and scalar multiples of module maps are those of the underlying morphisms. -/
theorem hom_add_smul {N N' : TwistedModuleCat ω L ψ hψ} (f f' : N ⟶ N') (r : k) :
    (f + f').hom = f.hom + f'.hom ∧ (r • f).hom = r • f.hom :=
  ⟨rfl, rfl⟩

/-- The action on morphisms is whiskering. -/
theorem action_hom {N N' : TwistedModuleCat ω L ψ hψ} (f : N ⟶ N') {d d' : VecG k ω}
    (g : d ⟶ d') :
    (f ⊵ᵣ d).hom = f.hom ▷ d ∧ (N ⊴ᵣ g).hom = N.X ◁ g :=
  ⟨rfl, rfl⟩

/-- The constraints are the associator and the right unitor of `Vec_G^ω`. -/
theorem constraints_hom (N : TwistedModuleCat ω L ψ hψ) (d d' : VecG k ω) :
    (αᵣ N d d').hom.hom = (α_ N.X d d').inv ∧
      (ρᵣ N : N ⊙ᵣ 𝟙_ (VecG k ω) ≅ N).hom.hom = (ρ_ N.X).hom :=
  ⟨rfl, rfl⟩

/-- Over the group algebra of the group with two elements every endomorphism of the algebra as a
module has equal diagonal entries: scaling the two basis vectors differently is no module map. -/
theorem diag_eq_of_moduleMap
    (f : regular₂ ⟶ regular₂) :
    mat f.hom (1 : (⊤ : Subgroup (Multiplicative (ZMod 2)))) (1 : (⊤ : Subgroup _)) =
      mat f.hom (⟨gen₂, trivial⟩ : (⊤ : Subgroup (Multiplicative (ZMod 2))))
        (⟨gen₂, trivial⟩ : (⊤ : Subgroup _)) := by
  classical
  let T : Subgroup (Multiplicative (ZMod 2)) := ⊤
  let x : T := ⟨gen₂, trivial⟩
  have h := IsModHom.smul_hom (A := (twistedGroupAlgebra
    (1 : groupCohomology.mulCocycles₃ (Multiplicative (ZMod 2)) ℚˣ) T 1
    (isTwistedCochain_one T)).X) (f := f.hom)
  have hx := congrFun (congrFun (congrArg mat h) ((x, (1 : T)) : T × T)) x
  let _ := Fintype.ofFinite T
  let g : subgroupObj (1 : groupCohomology.mulCocycles₃ (Multiplicative (ZMod 2)) ℚˣ) T ⟶
    subgroupObj _ T := f.hom
  change mat (twistedMul _ T 1 ≫ g) ((x, (1 : T)) : T × T) x =
    mat (subgroupObj _ T ◁ g ≫ twistedMul _ T 1) ((x, (1 : T)) : T × T) x at hx
  change mat g (1 : T) (1 : T) = mat g x x
  rw [mat_comp_apply, mat_comp_apply] at hx
  rw [Fintype.sum_eq_single (α := T) x (fun q hq => by
      rw [mat_twistedMul, if_neg (by simpa using hq.symm), zero_mul])] at hx
  have hsum := hx.trans (Fintype.sum_eq_single (α := T × T) (x, 1) (fun q hq => by
    rw [mat_whiskerLeft, mat_twistedMul]
    by_cases hq1 : x = q.1
    · rw [if_neg (c := q.1 * q.2 = x), mul_zero]
      intro hm
      rw [← hq1, mul_eq_left] at hm
      exact hq (Prod.ext hq1.symm hm)
    · simp [hq1]))
  rw [mat_whiskerLeft, mat_twistedMul] at hsum
  simpa [x] using hsum.symm

/-- Over the group algebra of the group with two elements no module lives on `δ_1` alone: the
degrees of a module are stable under left multiplication by the subgroup. -/
theorem not_exists_module_on_unit :
    ¬ ∃ N : TwistedModuleCat (1 : groupCohomology.mulCocycles₃ (Multiplicative (ZMod 2)) ℚˣ) ⊤ 1
      (isTwistedCochain_one ⊤), N.X = single ℚ 1 1 := by
  rintro ⟨⟨X, mX⟩, e⟩
  subst e
  classical
  let T : Subgroup (Multiplicative (ZMod 2)) := ⊤
  let x : T := ⟨gen₂, trivial⟩
  let ω₁ : groupCohomology.mulCocycles₃ (Multiplicative (ZMod 2)) ℚˣ := 1
  let _ := Fintype.ofFinite T
  let act : subgroupObj ω₁ T ⊗ single ℚ ω₁ 1 ⟶ single ℚ ω₁ 1 :=
    ModObj.smul (M := (twistedGroupAlgebra ω₁ T 1 (isTwistedCochain_one T)).X)
      (X := single ℚ ω₁ 1)
  have hA : twistedOne ω₁ T 1 ▷ single ℚ ω₁ 1 ≫ act = (λ_ _).hom :=
    ModObj.one_smul_self (twistedGroupAlgebra ω₁ T 1 (isTwistedCochain_one T)).X (single ℚ ω₁ 1)
  have hB : twistedMul ω₁ T 1 ▷ single ℚ ω₁ 1 ≫ act =
      (α_ _ _ _).hom ≫ subgroupObj ω₁ T ◁ act ≫ act :=
    ModObj.mul_smul_self (twistedGroupAlgebra ω₁ T 1 (isTwistedCochain_one T)).X (single ℚ ω₁ 1)
  have hzero : mat act ((x, PUnit.unit) : T × PUnit) PUnit.unit = 0 := by
    apply mat_eq_zero
    change (x : Multiplicative (ZMod 2)) * 1 ≠ 1
    rw [mul_one]
    decide
  have h1 := congrFun (congrFun (congrArg mat hA) (PUnit.unit, PUnit.unit)) PUnit.unit
  rw [mat_comp_apply] at h1
  have h1' := (Fintype.sum_eq_single (α := T × PUnit) (1, PUnit.unit) (fun q hq => by
    rw [mat_whiskerRight, mat_twistedOne]
    have hne : q.1 ≠ 1 := fun hq1 => hq (Prod.ext hq1 (Subsingleton.elim _ _))
    simp [hne])).symm.trans h1
  rw [mat_whiskerRight, mat_twistedOne, mat_leftUnitor_hom] at h1'
  have h2 := congrFun (congrFun (congrArg mat hB)
    ((((x, x), PUnit.unit)) : (T × T) × PUnit)) PUnit.unit
  rw [mat_comp_apply, mat_associator_hom_comp, mat_comp_apply] at h2
  have hxx : x * x = 1 := Subtype.ext (by decide)
  have h2' := ((Fintype.sum_eq_single (α := T × PUnit) (1, PUnit.unit) (fun q hq => by
    rw [mat_whiskerRight, mat_twistedMul]
    have hne : 1 ≠ q.1 := fun hq1 => hq (Prod.ext hq1.symm (Subsingleton.elim _ _))
    simp [hxx, hne])).symm.trans h2).trans (mul_eq_zero_of_right _
      (Fintype.sum_eq_zero (α := T × PUnit) _ fun q => by
        rw [mat_whiskerLeft]
        by_cases hq : x = q.1
        · have hz := hzero
          obtain ⟨q1, ⟨⟩⟩ := q
          simp only at hq
          subst hq
          simp [hz]
        · simp [hq]))
  rw [mat_whiskerRight, mat_twistedMul] at h2'
  simp [hxx] at h1' h2'
  rw [h2'] at h1'
  simp [ω₁] at h1'

/-- A morphism whose extension to a module map out of a free module vanishes is zero. -/
theorem eq_zero_of_lift_eq_zero {k : Type} [Field k] {G : Type} [Group G]
    {ω : groupCohomology.mulCocycles₃ G kˣ} (A : VecG k ω) [MonObj A] {X : VecG k ω}
    {N : CategoryTheory.Mod (VecG k ω) A} (j : X ⟶ N.X) (h : FreeLeftModule.lift j = 0) :
    j = 0 := by
  rw [← FreeLeftModule.gen_lift j, h]
  exact comp_zero

/-- Over the group algebra of the whole group with two elements, one object has only scalar
endomorphisms and maps nonzero to every nonzero module: there is one simple module. -/
theorem exists_scalar_generator :
    ∃ R : TwistedModuleCat (1 : groupCohomology.mulCocycles₃ (Multiplicative (ZMod 2)) ℚˣ) ⊤ 1
        (isTwistedCochain_one ⊤),
      (∀ p : R ⟶ R, ∃ r : ℚ, p = r • 𝟙 R) ∧
        ∀ N : TwistedModuleCat (1 : groupCohomology.mulCocycles₃ (Multiplicative (ZMod 2)) ℚˣ) ⊤ 1
          (isTwistedCochain_one ⊤), (∀ f : R ⟶ N, f = 0) → IsZero N := by
  classical
  let G := Multiplicative (ZMod 2)
  let ω₁ : groupCohomology.mulCocycles₃ G ℚˣ := 1
  let T : Subgroup G := ⊤
  let A := (twistedGroupAlgebra ω₁ T 1 (isTwistedCochain_one T)).X
  have hA := isTwistedGroupAlgebra_twistedGroupAlgebra ω₁ T 1 (isTwistedCochain_one T)
  refine ⟨FreeLeftModule.free A (single ℚ ω₁ 1), fun p => ?_, fun N hN => ?_⟩
  · exact hA.exists_eq_smul_id (single ℚ ω₁ 1) p
  · refine hA.isZero_of_forall_free N fun g f => ?_
    let j : single ℚ ω₁ 1 ⟶ A ⊗ single ℚ ω₁ g :=
      ofMat (Matrix.of fun _ (q : T × PUnit) => if q.1 = (⟨g⁻¹, trivial⟩ : T) then (1 : ℚ) else 0)
        (fun _ (q : T × PUnit) h => if_neg fun hq => h (by
          show (1 : G) = (q.1 : G) * g
          rw [hq]; exact (inv_mul_cancel g).symm))
    let φ := FreeLeftModule.lift
      (N := FreeLeftModule.free A (single ℚ ω₁ g)) j
    have hφ : φ ≠ 0 := by
      refine mt (eq_zero_of_lift_eq_zero A (N := FreeLeftModule.free A (single ℚ ω₁ g)) j)
        fun h0 => ?_
      have := congrFun (congrFun (congrArg mat h0) PUnit.unit)
        (((⟨g⁻¹, trivial⟩ : T), PUnit.unit) : T × PUnit)
      exact one_ne_zero (α := ℚ) ((if_pos rfl).symm.trans this)
    have := hA.isIso_of_ne_zero hφ
    exact (cancel_epi φ).1 ((hN (φ ≫ f)).trans comp_zero.symm)

/-- The simple modules are indexed by the cosets of `L`: the free modules on the lines have only
scalar endomorphisms and detect the nonzero modules, every nonzero map between two of them is
an isomorphism, and those on `δ_g` and `δ_h` are isomorphic exactly when `L g = L h`. -/
theorem simples_correspond_to_cosets {k : Type} [Field k] {G : Type} [Group G]
    (ω : groupCohomology.mulCocycles₃ G kˣ) (L : Subgroup G) [Finite L] (ψ : L → L → kˣ)
    (hψ : IsTwistedCochain ω L ψ) :
    ∃ S : G → TwistedModuleCat ω L ψ hψ,
      (∀ g, 𝟙 (S g) ≠ 0 ∧ ∀ p : S g ⟶ S g, ∃ r : k, p = r • 𝟙 (S g)) ∧
        (∀ g h (f : S g ⟶ S h), f ≠ 0 → IsIso f) ∧
        (∀ N : TwistedModuleCat ω L ψ hψ, (∀ g (f : S g ⟶ N), f = 0) → IsZero N) ∧
        ∀ g h, Nonempty (S g ≅ S h) ↔ g * h⁻¹ ∈ L := by
  classical
  let A := (twistedGroupAlgebra ω L ψ hψ).X
  have hA := isTwistedGroupAlgebra_twistedGroupAlgebra ω L ψ hψ
  refine ⟨fun g => FreeLeftModule.free A (single k ω g),
    fun g => ⟨hA.id_free_ne_zero _, hA.exists_eq_smul_id _⟩,
    fun g h f hf => hA.isIso_of_ne_zero hf, hA.isZero_of_forall_free, fun g h => ⟨?_, ?_⟩⟩
  · rintro ⟨i⟩
    have hi : i.hom ≠ 0 := fun h0 => hA.id_free_ne_zero (single k ω g)
      (i.hom_inv_id.symm.trans (by rw [h0, zero_comp]))
    by_contra hgh
    have hgen : FreeLeftModule.gen i.hom = 0 := hom_ext fun u q => by
      obtain ⟨(a : L), ⟨⟩⟩ := (q : L × PUnit)
      refine mat_eq_zero _ fun hdeg => hgh ?_
      change g = ((a : L) : G) * h at hdeg
      rw [hdeg, mul_inv_cancel_right]
      exact a.2
    refine hi ?_
    rw [← FreeLeftModule.lift_gen i.hom, hgen]
    exact CategoryTheory.Mod.hom_ext _ _
      ((congrArg (· ≫ _) (MonoidalPreadditive.whiskerLeft_zero)).trans zero_comp)
  · intro hgh
    let j : single k ω g ⟶ A ⊗ single k ω h :=
      ofMat (Matrix.of fun _ (q : L × PUnit) => if q.1 = (⟨g * h⁻¹, hgh⟩ : L) then (1 : k) else 0)
        (fun _ (q : L × PUnit) hne => if_neg fun hq => hne (by
          change g = (q.1 : G) * h
          rw [hq]
          exact (inv_mul_cancel_right g h).symm))
    let φ := FreeLeftModule.lift (N := FreeLeftModule.free A (single k ω h)) j
    have hφ : φ ≠ 0 := by
      refine mt (eq_zero_of_lift_eq_zero A (N := FreeLeftModule.free A (single k ω h)) j)
        fun h0 => ?_
      have := congrFun (congrFun (congrArg mat h0) PUnit.unit)
        (((⟨g * h⁻¹, hgh⟩ : L), PUnit.unit) : L × PUnit)
      exact one_ne_zero (α := k) ((if_pos rfl).symm.trans this)
    have := hA.isIso_of_ne_zero hφ
    exact ⟨asIso φ⟩

/-- The constant cochain trivializes `sign₂` on the trivial subgroup. -/
theorem isTwistedCochain_sign₂_bot :
    IsTwistedCochain sign₂ (⊥ : Subgroup (Multiplicative (ZMod 2))) 1 := by
  intro a b c
  have h : (1 : Multiplicative (ZMod 2)) ≠ gen₂ := by decide
  simp [Subsingleton.elim a 1, Subsingleton.elim b 1, Subsingleton.elim c 1, sign₂, h]

/-- For the cocycle that is `-1` at three copies of the generator of the group with two elements
the associativity constraint of the action at three such copies is `-1`. -/
theorem mat_actionAssocIso_sign₂ :
    let A := twistedGroupAlgebra sign₂ ⊥ 1 isTwistedCochain_sign₂_bot
    let R : TwistedModuleCat sign₂ ⊥ 1 isTwistedCochain_sign₂_bot :=
      { X := A.X, mod := ModObj.regular _ }
    let x := single ℚ sign₂ gen₂
    ∀ i j, mat (αᵣ (R ⊙ᵣ x) x x).hom.hom i j = (-1 : ℚ) := by
  intro A R x i j
  change mat (α_ (A.X ⊗ x) x x).inv i j = _
  let _ : Subsingleton A.X.ι := inferInstanceAs (Subsingleton (⊥ : Subgroup (Multiplicative (ZMod 2))))
  obtain ⟨⟨a, ⟨⟩⟩, ⟨⟨⟩, ⟨⟩⟩⟩ := i
  obtain ⟨⟨⟨b, ⟨⟩⟩, ⟨⟩⟩, ⟨⟩⟩ := j
  obtain rfl : b = a := Subsingleton.elim _ _
  erw [mat_associator_inv]
  have hb : A.X.deg b = 1 := congrArg Subtype.val (Subsingleton.elim (α := (⊥ : Subgroup (Multiplicative (ZMod 2)))) b 1)
  have hd : (A.X ⊗ x).deg (b, PUnit.unit) = gen₂ := by
    change A.X.deg b * gen₂ = gen₂
    rw [hb, one_mul]
  simp
  erw [hd]
  simp [x, sign₂]

end Modules

end TwistedGroupAlgebraSanity

end VecG

end TensorCat

end
