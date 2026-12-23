import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Algebra.DirectSum.Decomposition
import Mathlib.CategoryTheory.Limits.Shapes.ZeroObjects
import Mathlib.CategoryTheory.Preadditive.Basic
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
import Mathlib.RingTheory.TensorProduct.Maps

/-!
# Graded bimodules over a polynomial ring

For a commutative ring `k` and `R = k[x₁, …, xₙ]`, graded with every variable in degree two, we
define the category of `ℤ`-graded `R`-bimodules and degree preserving maps, with the regrading
functors and binary sums that the Rouquier complexes need.

A bimodule on which `k` acts centrally is a module over the enveloping algebra `R ⊗[k] R`, the
left factor giving the left action and the right factor the right action.
-/

universe u

open CategoryTheory MvPolynomial
open scoped TensorProduct

noncomputable section

namespace Canon.LinkHomology

/-- The polynomial ring `k[x₁, …, xₙ]` whose bimodules are considered. -/
abbrev SoergelRing (k : Type u) [CommRing k] (n : ℕ) : Type u := MvPolynomial (Fin n) k

/-- The enveloping algebra `R ⊗[k] R` of `R = k[x₁, …, xₙ]`; as `R` is commutative it is its own
opposite. -/
abbrev EnvelopingRing (k : Type u) [CommRing k] (n : ℕ) : Type u :=
  SoergelRing k n ⊗[k] SoergelRing k n

variable {k : Type u} [CommRing k] {n : ℕ}

/-- The element `x_i ⊗ 1`, which acts on a bimodule by `x_i` from the left. -/
def leftVar (i : Fin n) : EnvelopingRing k n := X i ⊗ₜ 1

/-- The element `1 ⊗ x_i`, which acts on a bimodule by `x_i` from the right. -/
def rightVar (i : Fin n) : EnvelopingRing k n := 1 ⊗ₜ X i

variable (k n) in
/-- A `ℤ`-graded bimodule over `R = k[x₁, …, xₙ]`, where `deg x_i = 2` and `k` acts centrally: a
module over `R ⊗[k] R` that is the direct sum of `k`-submodules indexed by the degree, such that
left and right multiplication by every variable raises the degree by two.


-/
structure GradedBimodule : Type (u + 1) where
  /-- The underlying type. -/
  carrier : Type u
  [addCommGroup : AddCommGroup carrier]
  [module : Module k carrier]
  [bimodule : Module (EnvelopingRing k n) carrier]
  [isScalarTower : IsScalarTower k (EnvelopingRing k n) carrier]
  /-- The part of each degree. -/
  grading : ℤ → Submodule k carrier
  isInternal : DirectSum.IsInternal grading
  leftVar_smul_mem : ∀ (i : Fin n) {d : ℤ} {x : carrier},
    x ∈ grading d → leftVar (k := k) i • x ∈ grading (d + 2)
  rightVar_smul_mem : ∀ (i : Fin n) {d : ℤ} {x : carrier},
    x ∈ grading d → rightVar (k := k) i • x ∈ grading (d + 2)

namespace GradedBimodule

instance (M : GradedBimodule k n) : AddCommGroup M.carrier := M.addCommGroup

instance (M : GradedBimodule k n) : Module k M.carrier := M.module

instance (M : GradedBimodule k n) : Module (EnvelopingRing k n) M.carrier := M.bimodule

instance (M : GradedBimodule k n) : IsScalarTower k (EnvelopingRing k n) M.carrier :=
  M.isScalarTower

instance : CoeSort (GradedBimodule k n) (Type u) := ⟨carrier⟩

/-- A map of graded bimodules: a bimodule map that preserves the degree. -/
@[ext]
structure Hom (M N : GradedBimodule k n) : Type u where
  /-- The underlying map, linear for the left and right actions. -/
  toLinearMap : M.carrier →ₗ[EnvelopingRing k n] N.carrier
  map_mem : ∀ {d : ℤ} {x : M.carrier}, x ∈ M.grading d → toLinearMap x ∈ N.grading d

instance : Category (GradedBimodule k n) where
  Hom := Hom
  id M := ⟨LinearMap.id, fun h ↦ h⟩
  comp f g := ⟨g.toLinearMap ∘ₗ f.toLinearMap, fun h ↦ g.map_mem (f.map_mem h)⟩

variable {M N L : GradedBimodule k n}

@[ext]
lemma hom_ext {f g : M ⟶ N} (h : f.toLinearMap = g.toLinearMap) : f = g :=
  Hom.ext h

@[simp]
lemma id_toLinearMap : (𝟙 M : M ⟶ M).toLinearMap = LinearMap.id := rfl

@[simp]
lemma comp_toLinearMap (f : M ⟶ N) (g : N ⟶ L) :
    (f ≫ g).toLinearMap = g.toLinearMap ∘ₗ f.toLinearMap := rfl

instance : Zero (M ⟶ N) := ⟨⟨0, fun _ ↦ Submodule.zero_mem _⟩⟩

instance : Add (M ⟶ N) :=
  ⟨fun f g ↦ ⟨f.toLinearMap + g.toLinearMap, fun h ↦
    Submodule.add_mem _ (f.map_mem h) (g.map_mem h)⟩⟩

instance : Neg (M ⟶ N) :=
  ⟨fun f ↦ ⟨-f.toLinearMap, fun h ↦ Submodule.neg_mem _ (f.map_mem h)⟩⟩

instance : Sub (M ⟶ N) :=
  ⟨fun f g ↦ ⟨f.toLinearMap - g.toLinearMap, fun h ↦
    Submodule.sub_mem _ (f.map_mem h) (g.map_mem h)⟩⟩

instance : SMul ℕ (M ⟶ N) :=
  ⟨fun a f ↦ ⟨a • f.toLinearMap, fun h ↦ nsmul_mem (f.map_mem h) a⟩⟩

instance : SMul ℤ (M ⟶ N) :=
  ⟨fun a f ↦ ⟨a • f.toLinearMap, fun h ↦ zsmul_mem (f.map_mem h) a⟩⟩

@[simp]
lemma zero_toLinearMap : (0 : M ⟶ N).toLinearMap = 0 := rfl

@[simp]
lemma add_toLinearMap (f g : M ⟶ N) :
    (f + g).toLinearMap = f.toLinearMap + g.toLinearMap := rfl

@[simp]
lemma neg_toLinearMap (f : M ⟶ N) : (-f).toLinearMap = -f.toLinearMap := rfl

@[simp]
lemma sub_toLinearMap (f g : M ⟶ N) :
    (f - g).toLinearMap = f.toLinearMap - g.toLinearMap := rfl

lemma toLinearMap_injective :
    Function.Injective (fun f : M ⟶ N ↦ f.toLinearMap) := fun _ _ h ↦ hom_ext h

instance : AddCommGroup (M ⟶ N) :=
  toLinearMap_injective.addCommGroup _ rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

instance : Preadditive (GradedBimodule k n) where
  add_comp _ _ _ f f' g := hom_ext (LinearMap.comp_add _ _ g.toLinearMap)
  comp_add _ _ _ f g g' := hom_ext (LinearMap.add_comp f.toLinearMap _ _)

/-- Degrees moved by `s` again give a direct sum. -/
lemma isInternal_shiftGrading (M : GradedBimodule k n) (s : ℤ) :
    DirectSum.IsInternal fun d ↦ M.grading (d - s) :=
    (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).2
      ⟨M.isInternal.submodule_iSupIndep.comp (sub_left_injective),
        by
          rw [← M.isInternal.submodule_iSup_eq_top]
          exact (Equiv.subRight s).iSup_comp (g := M.grading)⟩

/-- `M.shift s`, written `M{s}`, is the grading shift of `M` up by `s`: it is `M` with every
degree raised by `s`.


-/
abbrev shift (M : GradedBimodule k n) (s : ℤ) : GradedBimodule k n where
  carrier := M.carrier
  grading d := M.grading (d - s)
  isInternal := M.isInternal_shiftGrading s
  leftVar_smul_mem i d x h := by
    have := M.leftVar_smul_mem i h
    rwa [sub_add_eq_add_sub] at this
  rightVar_smul_mem i d x h := by
    have := M.rightVar_smul_mem i h
    rwa [sub_add_eq_add_sub] at this

/-- The map `M{s} ⟶ N{s}` with the same underlying function as `f`. -/
def shiftMap (f : M ⟶ N) (s : ℤ) : M.shift s ⟶ N.shift s :=
  ⟨f.toLinearMap, fun h ↦ f.map_mem h⟩

@[simp]
lemma shiftMap_zero (s : ℤ) : shiftMap (0 : M ⟶ N) s = 0 := rfl

lemma shiftMap_comp (f : M ⟶ N) (g : N ⟶ L) (s : ℤ) :
    shiftMap (f ≫ g) s = shiftMap f s ≫ shiftMap g s := rfl

/-- Regrading by `s` as a functor. -/
def shiftFunctor (s : ℤ) : GradedBimodule k n ⥤ GradedBimodule k n where
  obj M := M.shift s
  map f := shiftMap f s

instance (s : ℤ) : (shiftFunctor (k := k) (n := n) s).Additive where

variable (k n) in
/-- The product `R ⊗[k] R → R`, through which the enveloping algebra acts on `R`. -/
def envelopingMul : EnvelopingRing k n →ₐ[k] SoergelRing k n :=
  Algebra.TensorProduct.lmul' k

variable (k n) in
/-- The polynomials are the direct sum of their weighted homogeneous parts. -/
lemma isInternal_unitGrading :
    DirectSum.IsInternal (weightedHomogeneousSubmodule k fun _ : Fin n ↦ (2 : ℤ)) :=
  letI := weightedDecomposition k (fun _ : Fin n ↦ (2 : ℤ))
  DirectSum.Decomposition.isInternal _

variable (k n) in
/-- The bimodule `R`: both actions are multiplication, and `x_i` has degree `2`.

-/
def unit : GradedBimodule k n :=
  letI : Module (EnvelopingRing k n) (SoergelRing k n) :=
    Module.compHom _ (envelopingMul k n).toRingHom
  haveI : IsScalarTower k (EnvelopingRing k n) (SoergelRing k n) :=
    ⟨fun a e f ↦ by
      change envelopingMul k n (a • e) * f = a • (envelopingMul k n e * f)
      rw [map_smul, smul_mul_assoc]⟩
  { carrier := SoergelRing k n
    grading := weightedHomogeneousSubmodule k (fun _ ↦ (2 : ℤ))
    isInternal := isInternal_unitGrading k n
    leftVar_smul_mem := fun i d x h ↦ by
      change envelopingMul k n _ * x ∈ _
      simp only [envelopingMul, leftVar, Algebra.TensorProduct.lmul'_apply_tmul,
        mul_one, add_comm d]
      exact (isWeightedHomogeneous_X k _ i).mul h
    rightVar_smul_mem := fun i d x h ↦ by
      change envelopingMul k n _ * x ∈ _
      simp only [envelopingMul, rightVar, Algebra.TensorProduct.lmul'_apply_tmul,
        one_mul, add_comm d]
      exact (isWeightedHomogeneous_X k _ i).mul h }

/-- The sums of the parts of equal degree of two bimodules give a direct sum. -/
lemma isInternal_prodGrading (M N : GradedBimodule k n) :
    DirectSum.IsInternal fun d ↦ (M.grading d).prod (N.grading d) := by
  rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
  constructor
  · refine iSupIndep_def.2 fun d ↦ disjoint_iff_inf_le.2 fun x hx ↦ ?_
    obtain ⟨hx, hx'⟩ := hx
    have h := iSup₂_le (f := fun e (_ : e ≠ d) ↦ (M.grading e).prod (N.grading e))
      (a := (⨆ e, ⨆ (_ : e ≠ d), M.grading e).prod (⨆ e, ⨆ (_ : e ≠ d), N.grading e))
      (fun e he ↦ Submodule.prod_mono (le_iSup₂_of_le e he le_rfl)
        (le_iSup₂_of_le e he le_rfl)) hx'
    simp only [SetLike.mem_coe, Submodule.mem_prod] at hx h
    exact (Submodule.mem_bot _).2 (Prod.ext
      ((Submodule.mem_bot _).1
        ((M.isInternal.submodule_iSupIndep d).le_bot ⟨hx.1, h.1⟩))
      ((Submodule.mem_bot _).1
        ((N.isInternal.submodule_iSupIndep d).le_bot ⟨hx.2, h.2⟩)))
  · refine eq_top_iff.2 fun x _ ↦ ?_
    have h₁ : ∀ a : M.carrier, (a, (0 : N.carrier)) ∈ ⨆ d, (M.grading d).prod (N.grading d) := by
      intro a
      have ha : a ∈ ⨆ d, M.grading d := by simp [M.isInternal.submodule_iSup_eq_top]
      refine Submodule.iSup_induction _ (motive := fun a ↦
        (a, (0 : N.carrier)) ∈ ⨆ d, (M.grading d).prod (N.grading d)) ha
        (fun d a had ↦ Submodule.mem_iSup_of_mem d ⟨had, Submodule.zero_mem _⟩)
        (Submodule.zero_mem _) (fun a b ha hb ↦ ?_)
      have := Submodule.add_mem _ ha hb
      rwa [Prod.mk_add_mk, add_zero] at this
    have h₂ : ∀ b : N.carrier, ((0 : M.carrier), b) ∈ ⨆ d, (M.grading d).prod (N.grading d) := by
      intro b
      have hb : b ∈ ⨆ d, N.grading d := by simp [N.isInternal.submodule_iSup_eq_top]
      refine Submodule.iSup_induction _ (motive := fun b ↦
        ((0 : M.carrier), b) ∈ ⨆ d, (M.grading d).prod (N.grading d)) hb
        (fun d b hbd ↦ Submodule.mem_iSup_of_mem d ⟨Submodule.zero_mem _, hbd⟩)
        (Submodule.zero_mem _) (fun a b ha hb ↦ ?_)
      have := Submodule.add_mem _ ha hb
      rwa [Prod.mk_add_mk, add_zero] at this
    have := Submodule.add_mem _ (h₁ x.1) (h₂ x.2)
    rwa [Prod.mk_add_mk, add_zero, zero_add] at this

/-- The direct sum of two graded bimodules, with degree `d` part the sum of the two degree `d`
parts. -/
abbrev prod (M N : GradedBimodule k n) : GradedBimodule k n where
  carrier := M.carrier × N.carrier
  grading d := (M.grading d).prod (N.grading d)
  isInternal := isInternal_prodGrading M N
  leftVar_smul_mem i _ _ h := ⟨M.leftVar_smul_mem i h.1, N.leftVar_smul_mem i h.2⟩
  rightVar_smul_mem i _ _ h := ⟨M.rightVar_smul_mem i h.1, N.rightVar_smul_mem i h.2⟩

/-- The projection to the first summand. -/
def fst (M N : GradedBimodule k n) : M.prod N ⟶ M :=
  ⟨LinearMap.fst _ _ _, fun h ↦ h.1⟩

/-- The projection to the second summand. -/
def snd (M N : GradedBimodule k n) : M.prod N ⟶ N :=
  ⟨LinearMap.snd _ _ _, fun h ↦ h.2⟩

/-- The map to a direct sum with given components. -/
def prodLift (f : L ⟶ M) (g : L ⟶ N) : L ⟶ M.prod N :=
  ⟨f.toLinearMap.prod g.toLinearMap, fun h ↦ ⟨f.map_mem h, g.map_mem h⟩⟩

@[reassoc (attr := simp)]
lemma prodLift_fst (f : L ⟶ M) (g : L ⟶ N) : prodLift f g ≫ fst M N = f := rfl

@[reassoc (attr := simp)]
lemma prodLift_snd (f : L ⟶ M) (g : L ⟶ N) : prodLift f g ≫ snd M N = g := rfl

lemma prod_hom_ext {f g : L ⟶ M.prod N} (h₁ : f ≫ fst M N = g ≫ fst M N)
    (h₂ : f ≫ snd M N = g ≫ snd M N) : f = g :=
  hom_ext (LinearMap.ext fun x ↦ Prod.ext
    (LinearMap.congr_fun (congrArg Hom.toLinearMap h₁) x)
    (LinearMap.congr_fun (congrArg Hom.toLinearMap h₂) x))

variable (k) in
/-- The zero module is the direct sum of zero parts. -/
lemma isInternal_zeroGrading :
    DirectSum.IsInternal fun _ : ℤ ↦ (⊥ : Submodule k PUnit) :=
  (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).2
    ⟨fun _ ↦ disjoint_bot_left, Subsingleton.elim _ _⟩

variable (k n) in
/-- The zero bimodule. -/
def zeroBimodule : GradedBimodule k n where
  carrier := PUnit
  grading _ := ⊥
  isInternal := isInternal_zeroGrading k
  leftVar_smul_mem _ _ _ _ := Subsingleton.elim _ _
  rightVar_smul_mem _ _ _ _ := Subsingleton.elim _ _

instance : Limits.HasZeroObject (GradedBimodule k n) :=
  ⟨zeroBimodule k n,
    { unique_to := fun M ↦ ⟨⟨⟨0⟩, fun f ↦ hom_ext <| LinearMap.ext fun x ↦ by
        cases x; exact (map_zero f.toLinearMap).trans (map_zero (0 : M.carrier →ₗ[EnvelopingRing k n]
          M.carrier)).symm⟩⟩
      unique_from := fun M ↦ ⟨⟨⟨0⟩, fun f ↦ hom_ext <| LinearMap.ext fun x ↦
        Subsingleton.elim (α := PUnit) _ _⟩⟩ }⟩

end GradedBimodule

end Canon.LinkHomology
