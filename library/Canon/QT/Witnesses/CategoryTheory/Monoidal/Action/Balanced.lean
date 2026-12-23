import Canon.CategoryTheory.Monoidal.Action.Balanced
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
import Mathlib.CategoryTheory.Monoidal.Types.Basic

universe u

open CategoryTheory MonoidalCategory MonoidalCategory.MonoidalLeftAction
  MonoidalCategory.MonoidalRightAction

namespace QT.Witnesses.CategoryTheory.Monoidal.Action.Balanced

/-- The tensor product `⊗ : A × A → A` of `A = ModuleCat ℚ`, with balancing the associator
`(m ⊗ a) ⊗ n ≅ m ⊗ (a ⊗ n)`: `A` as a right and a left module over itself (Cooke, Excision of
skein categories and factorisation homology, Definition 1.12). -/
noncomputable def tensorBalanced :
    BalancedFunctor ℚ (ModuleCat.{0} ℚ) (ModuleCat.{0} ℚ) (ModuleCat.{0} ℚ)
      (ModuleCat.{0} ℚ) := by
  have : (curriedTensor (ModuleCat.{0} ℚ)).Additive := ⟨fun {_ _ _ _} => by ext; simp⟩
  have : (curriedTensor (ModuleCat.{0} ℚ)).Linear ℚ := ⟨fun {_ _} _ _ => by ext; simp⟩
  have : ∀ m : ModuleCat.{0} ℚ, ((curriedTensor (ModuleCat.{0} ℚ)).obj m).Additive :=
    fun _ => ⟨fun {_ _ _ _} => by simp⟩
  have : ∀ m : ModuleCat.{0} ℚ, ((curriedTensor (ModuleCat.{0} ℚ)).obj m).Linear ℚ :=
    fun _ => ⟨fun {_ _} _ _ => by simp⟩
  exact { functor := curriedTensor (ModuleCat.{0} ℚ)
          balancing := fun m a n => α_ m a n
          naturality_left := by intros; simp
          naturality_mid := by intros; simp
          naturality_right := by intros; simp
          balancing_assoc := by intros; simp
          balancing_unit := by intros; simp }

/-- The balanced natural transformation `2 • 𝟙 : tensorBalanced ⟶ tensorBalanced`, multiplication
by `2` on every `m ⊗ n` (Cooke, Definition 1.13). -/
noncomputable def twoSmulTensorBalanced :
    BalancedFunctor.Hom tensorBalanced tensorBalanced where
  natTrans := (2 : ℚ) • 𝟙 tensorBalanced.functor
  comm m a n := by simp [NatTrans.app_smul]

/-- The symmetric monoidal category of types as a bimodule over itself: left and right actions by
`×`, middle associator the associator `(a × m) × b ≅ a × (m × b)`. -/
instance typesSelfBimodule : BimoduleAction (Type u) (Type u) (Type u) where
  middleAssoc a m b := α_ a m b
  middleAssoc_naturality_left := by intros; rfl
  middleAssoc_naturality_mid := by intros; rfl
  middleAssoc_naturality_right := by intros; rfl
  pentagon_left := by intros; rfl
  pentagon_right := by intros; rfl
  triangle_left := by intros; rfl
  triangle_right := by intros; rfl

/-- The identity functor of the self-bimodule `Type`, balanced by the symmetry
`m × x ≅ x × m` (Ben-Zvi–Brochier–Jordan, §3: a commutative monoidal category is balanced over
itself). -/
def typesBraidingBalanced :
    BimoduleAction.BalancedFunctor Type Type Type where
  functor := 𝟭 Type
  balancing m x := β_ m x
  naturality_left := by intros; rfl
  naturality_right := by intros; rfl
  balancing_tensor := by intros; rfl
  balancing_unit := by intros; rfl

/-- The object `(ℚ, ℚ)` of Tambara's generator quiver for `M = N = A = ModuleCat ℚ` (Cooke,
Definition 1.16). -/
noncomputable def rationalsPairObj :
    RelativeTensor.Obj (ModuleCat.{0} ℚ) (ModuleCat.{0} ℚ) (ModuleCat.{0} ℚ) :=
  ⟨ModuleCat.of ℚ ℚ, ModuleCat.of ℚ ℚ⟩

end QT.Witnesses.CategoryTheory.Monoidal.Action.Balanced

