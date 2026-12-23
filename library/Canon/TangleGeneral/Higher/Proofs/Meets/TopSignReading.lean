import Canon.Bridge.Proofs.Tangle.Higher.Tower.WhiskerRight
import Canon.Lemmas.Bordism.Higher.BoxImage
import Canon.TangleGeneral.Higher.Proofs.Pairs.TopSigned

/-!
# Readings with a sign

A continuous function on an extended simplex which does not vanish has one sign, so continuous
families of signs are constant.  A family read by a weak equivalence is therefore read, with
signs, by a weak equivalence from the parameters with a sign.

## Main definitions

* `TangleGeneral.Higher.signOf`: the sign of a nonzero value.
* `TangleGeneral.Higher.readWithSign f`: a reading with the sign of the parameters.

## Main results

* `TangleGeneral.Higher.isIso_constSigns`: families of signs are constant.
* `TangleGeneral.Higher.isWeakEquivalence_readWithSign`: **the readings with a sign.**
-/

open CategoryTheory MonoidalCategory Simplicial Opposite
open HigherBord HigherTangle
open HigherCat (extSimplexTop)

noncomputable section

namespace TangleGeneral.Higher

/-- The sign of a nonzero value: true when positive. -/
def signOf : C({x : ℝ // x ≠ 0}, Bool) :=
  ⟨fun x ↦ decide (0 < (x : ℝ)), (continuous_bool_rng true).2 ⟨by
      convert isClosed_le (continuous_const (y := (0 : ℝ)))
        (continuous_subtype_val (p := fun x : ℝ ↦ x ≠ 0)) using 1
      ext x
      simpa using (x.2.symm.le_iff_lt).symm, by
      convert isOpen_lt (continuous_const (y := (0 : ℝ)))
        (continuous_subtype_val (p := fun x : ℝ ↦ x ≠ 0)) using 1
      ext x
      simp⟩⟩

/-- Signs as constant families. -/
def constSigns : ((Functor.const SimplexCategoryᵒᵖ).obj Bool : SSet.{0}) ⟶
    ContinuousMap.yonedaPresheaf extSimplexTop Bool where
  app L := ↾fun b ↦ (ContinuousMap.const (ExtSimplex L.unop.len) (show Bool from b) :
    C(ExtSimplex L.unop.len, Bool))
  naturality _ _ _ := rfl

/-- **Continuous families of signs are constant.** -/
theorem isIso_constSigns : IsIso constSigns := by
  have : ∀ L, IsIso (constSigns.app L) := fun L ↦ (isIso_iff_bijective _).2 ⟨
    fun (b : Bool) (b' : Bool) e ↦
    ContinuousMap.congr_fun (show (ContinuousMap.const (ExtSimplex L.unop.len) b :
      C(ExtSimplex L.unop.len, Bool)) = ContinuousMap.const _ b' from e) (ExtSimplex.vertex 0),
    fun v ↦ ⟨(show C(ExtSimplex L.unop.len, Bool) from v) (ExtSimplex.vertex 0),
      ContinuousMap.ext fun s ↦ (ExtSimplex.preconnectedSpace _).constant
        (show C(ExtSimplex L.unop.len, Bool) from v).continuous⟩⟩
  exact NatIso.isIso_of_isIso_app _

variable {S : SSet.{0}} {Y : Type} [TopologicalSpace Y]

/-- Families of pairs with a sign are pairs of families. -/
def pairSignIso : ((ContinuousMap.yonedaPresheaf extSimplexTop Y : SSet.{0}) ⊗
      ContinuousMap.yonedaPresheaf extSimplexTop Bool : SSet.{0}) ≅
    (ContinuousMap.yonedaPresheaf extSimplexTop (Y × Bool) : SSet.{0}) :=
  NatIso.ofComponents (fun L ↦ Equiv.toIso
    { toFun := fun x ↦ (show C(ExtSimplex L.unop.len, Y) from x.1).prodMk
        (show C(ExtSimplex L.unop.len, Bool) from x.2)
      invFun := fun x ↦ (ContinuousMap.fst.comp (show C(ExtSimplex L.unop.len, Y × Bool) from x),
        ContinuousMap.snd.comp (show C(ExtSimplex L.unop.len, Y × Bool) from x))
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl })
    fun _ ↦ rfl

/-- **A reading with the sign of the parameters.** -/
def readWithSign (f : S ⟶ ContinuousMap.yonedaPresheaf extSimplexTop Y) :
    withSign S ⟶ ContinuousMap.yonedaPresheaf extSimplexTop (Y × Bool) :=
  (f ▷ _) ≫ ((ContinuousMap.yonedaPresheaf extSimplexTop Y : SSet.{0}) ◁ constSigns) ≫
    pairSignIso.hom

/-- **Readings by weak equivalences stay so with signs.** -/
theorem isWeakEquivalence_readWithSign {f : S ⟶ ContinuousMap.yonedaPresheaf extSimplexTop Y}
    (hf : Canon.IsWeakEquivalence f) : Canon.IsWeakEquivalence (readWithSign f) := by
  have := isIso_constSigns
  exact ((HigherCat.Bridge.isWeakEquivalence_iff _).2
    (HigherCat.Bridge.isWeakEquivalence_whiskerRight
      ((HigherCat.Bridge.isWeakEquivalence_iff _).1 hf) _)).comp
    ((Canon.IsWeakEquivalence.of_isIso _).comp (Canon.IsWeakEquivalence.of_isIso pairSignIso.hom))

end TangleGeneral.Higher
