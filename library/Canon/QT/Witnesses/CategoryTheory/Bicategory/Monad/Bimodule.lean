import Canon.CategoryTheory.Bicategory.Monad.Bimodule
import Mathlib.CategoryTheory.Category.Cat
import Mathlib.CategoryTheory.Category.Preorder


open CategoryTheory CategoryTheory.Bicategory

namespace QT.Witnesses.CategoryTheory.Bicategory.Monad.Bimodule

abbrev nat : Cat.{0, 0} := Cat.of ℕ

instance instSubsingletonHom (x y : nat) : Subsingleton (x ⟶ y) :=
  inferInstanceAs (Subsingleton (ULift (PLift (@LE.le ℕ _ x y))))

def ofMono (f : ℕ → ℕ) (hf : Monotone f) : nat ⟶ nat := (Monotone.functor hf).toCatHom

def le2 {F G : nat ⟶ nat}
    (h : ∀ n : ℕ, @LE.le ℕ _ (F.toFunctor.obj n) (G.toFunctor.obj n)) : F ⟶ G :=
  ⟨{ app := fun n => ULift.up (PLift.up (h n))
     naturality := fun _ _ _ => Subsingleton.elim _ _ }⟩

theorem thin {F G : nat ⟶ nat} (η θ : F ⟶ G) : η = θ :=
  Cat.Hom₂.ext (NatTrans.ext (funext fun _ => Subsingleton.elim _ _))

def lo : nat ⟶ nat := ofMono (fun n => n - 1) fun _ _ h => Nat.sub_le_sub_right h 1

def ro : nat ⟶ nat := ofMono (fun n => n + 1) fun _ _ h => Nat.add_le_add_right h 1

def clo : nat ⟶ nat := lo ≫ ro

instance instMonObjClo : MonObj clo where
  one := le2 fun n => show n ≤ n - 1 + 1 by omega
  mul := le2 fun n => show n - 1 + 1 - 1 + 1 ≤ n - 1 + 1 by omega
  one_mul := thin _ _
  mul_one := thin _ _
  mul_assoc := thin _ _

def shift : nat ⟶ nat := clo ≫ ro

def closureLMod : MonadLMod nat clo where
  X := clo
  actCod := monadMul clo
  actCod_one := thin _ _
  actCod_assoc := thin _ _

def succLMod : MonadLMod nat clo where
  X := ro
  actCod := le2 fun n => show n + 1 - 1 + 1 ≤ n + 1 by omega
  actCod_one := thin _ _
  actCod_assoc := thin _ _

def predRMod : MonadRMod clo nat where
  X := lo
  actDom := le2 fun n => show n - 1 + 1 - 1 ≤ n - 1 by omega
  one_actDom := thin _ _
  mul_actDom := thin _ _

def closureRMod : MonadRMod clo nat where
  X := clo
  actDom := monadMul clo
  one_actDom := thin _ _
  mul_actDom := thin _ _

def shiftBimod : MonadBimod clo clo where
  X := shift
  actDom := le2 fun n => show n - 1 + 1 - 1 + 1 + 1 ≤ n - 1 + 1 + 1 by omega
  one_actDom := thin _ _
  mul_actDom := thin _ _
  actCod := le2 fun n => show n - 1 + 1 + 1 - 1 + 1 ≤ n - 1 + 1 + 1 by omega
  actCod_one := thin _ _
  actCod_assoc := thin _ _
  middle_assoc := thin _ _

def closureBimod : MonadBimod clo clo where
  X := clo
  actDom := monadMul clo
  one_actDom := thin _ _
  mul_actDom := thin _ _
  actCod := monadMul clo
  actCod_one := thin _ _
  actCod_assoc := thin _ _
  middle_assoc := thin _ _

def closureToSuccLHom : MonadLMod.Hom closureLMod succLMod where
  hom := le2 fun n => show n - 1 + 1 ≤ n + 1 by omega
  comm := thin _ _

def predToClosureRHom : MonadRMod.Hom predRMod closureRMod where
  hom := le2 fun n => show n - 1 ≤ n - 1 + 1 by omega
  comm := thin _ _

def closureToShiftBimodHom : MonadBimod.Hom closureBimod shiftBimod where
  hom := le2 fun n => show n - 1 + 1 ≤ n - 1 + 1 + 1 by omega
  commDom := thin _ _
  commCod := thin _ _

def closureSep : SeparabilitySection clo where
  sec := le2 fun n => show n - 1 + 1 ≤ n - 1 + 1 - 1 + 1 by omega
  sec_mul := thin _ _
  mul_sec_dom := thin _ _
  mul_sec_cod := thin _ _

def closureRelTensor : RelativeTensor closureSep closureLMod closureRMod where
  X := clo ≫ clo
  π := 𝟙 _
  ι := 𝟙 _
  ι_π := thin _ _
  π_ι := thin _ _

def predSuccAdj : Bicategory.Adjunction lo ro where
  unit := le2 fun n => show n ≤ n - 1 + 1 by omega
  counit := le2 fun n => show n + 1 - 1 ≤ n by omega
  left_triangle := Cat.Hom₂.ext (NatTrans.ext (funext fun _ => Subsingleton.elim _ _))
  right_triangle := Cat.Hom₂.ext (NatTrans.ext (funext fun _ => Subsingleton.elim _ _))

def predSuccSplit : MonadSplitting clo lo ro where
  adj := predSuccAdj
  ψ := Iso.refl _
  unit_ψ := thin _ _
  mul_ψ := thin _ _



end QT.Witnesses.CategoryTheory.Bicategory.Monad.Bimodule
