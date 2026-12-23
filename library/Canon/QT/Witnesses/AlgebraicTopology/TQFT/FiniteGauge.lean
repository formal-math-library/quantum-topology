import Canon.AlgebraicTopology.TQFT.FiniteGauge
import Canon.AlgebraicTopology.TQFT.FiniteGauge.Sanity
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Data.ZMod.Basic

open CategoryTheory MulOpposite

noncomputable section

namespace QT.Witnesses.AlgebraicTopology.TQFT.FiniteGauge

/-- The cyclic group `ℤ/n`, written multiplicatively, with the discrete topology. -/
def Cyclic (n : ℕ) : Type := Multiplicative (ZMod n)

instance (n : ℕ) : Group (Cyclic n) := inferInstanceAs (Group (Multiplicative (ZMod n)))

instance (n : ℕ) : DecidableEq (Cyclic n) :=
  inferInstanceAs (DecidableEq (Multiplicative (ZMod n)))

instance (n : ℕ) : TopologicalSpace (Cyclic n) := ⊥

instance (n : ℕ) : DiscreteTopology (Cyclic n) := ⟨rfl⟩

/-- The generator `1 ∈ ℤ/n` of the cyclic group. -/
def Cyclic.gen (n : ℕ) : Cyclic n := Multiplicative.ofAdd (1 : ZMod n)

/-- The generator of `ℤ/2` is not the identity. -/
theorem Cyclic.gen_two_ne_one : Cyclic.gen 2 ≠ 1 := by decide

variable (F : Type) [Group F] [TopologicalSpace F] [DiscreteTopology F]
variable (X : Type) [TopologicalSpace X]

/-- The trivial principal `F`-bundle `X × F → X` over `X`, `F` acting by right translation in the
fibre, trivialised by the identity over the whole base. -/
abbrev trivialBundle : PrincipalBundle.{0} F X :=
  letI : MulAction Fᵐᵒᵖ (X × F) :=
    { smul a x := (x.1, x.2 * a.unop)
      one_smul x := Prod.ext rfl (mul_one x.2)
      mul_smul a b x := Prod.ext rfl (mul_assoc _ _ _).symm }
  haveI : ContinuousSMul Fᵐᵒᵖ (X × F) :=
    ⟨continuous_snd.fst.prodMk (continuous_snd.snd.mul (continuous_unop.comp continuous_fst))⟩
  { E := X × F
    proj := Prod.fst
    proj_smul := fun _ _ => rfl
    exists_trivialization := fun _ => ⟨
      { toOpenPartialHomeomorph := (Homeomorph.refl (X × F)).toOpenPartialHomeomorph
        baseSet := Set.univ
        open_baseSet := isOpen_univ
        source_eq := by
          simp only [Homeomorph.refl_toOpenPartialHomeomorph,
            OpenPartialHomeomorph.refl_partialEquiv, PartialEquiv.refl_source, Set.preimage_univ]
        target_eq := by
          simp only [Homeomorph.refl_toOpenPartialHomeomorph,
            OpenPartialHomeomorph.refl_partialEquiv, PartialEquiv.refl_target, Set.univ_prod_univ]
        proj_toFun := fun _ _ => rfl }, trivial, fun _ _ _ => rfl⟩ }

/-- Left translation by `g` in the fibre of the trivial bundle over `X`: a gauge transformation
(Freed–Quinn, p. 4), equivariant for the right action and covering the identity of `X`. -/
def leftMul (g : F) : PrincipalBundle.Hom (trivialBundle F X) (trivialBundle F X) :=
  PrincipalBundle.Hom.mk
    ⟨fun x : X × F => (x.1, g * x.2), continuous_fst.prodMk (continuous_const.mul continuous_snd)⟩
    (fun _ => rfl) (fun _ _ => Prod.ext rfl (mul_assoc _ _ _).symm)

/-- The fibre component of `leftMul F X g` at `(x, f)` is `g * f`. -/
theorem leftMul_toFun_snd (g : F) (x : X) (f : F) :
    ((leftMul F X g).toFun (x, f)).2 = g * f := rfl

/-- The identity morphism of the trivial bundle acts trivially on the fibre. -/
theorem id_toFun_snd (x : X) (f : F) :
    ((𝟙 (trivialBundle F X) : PrincipalBundle.Hom _ _).toFun (x, f)).2 = f := rfl

/-- Left translation by `g ≠ 1` is not the identity morphism of the trivial bundle, as soon as
the base is non-empty. -/
theorem leftMul_ne_id [Nonempty X] {g : F} (hg : g ≠ 1) :
    leftMul F X g ≠ (𝟙 (trivialBundle F X) : PrincipalBundle.Hom _ _) := fun h => hg <| by
  obtain ⟨x⟩ := ‹Nonempty X›
  have h1 : ((leftMul F X g).toFun (x, (1 : F))).2 =
      ((𝟙 (trivialBundle F X) : PrincipalBundle.Hom _ _).toFun (x, (1 : F))).2 := by rw [h]
  rwa [leftMul_toFun_snd, id_toFun_snd, mul_one] at h1

/-- Model (the structure `PrincipalBundle.Hom`; Freed, The cobordism hypothesis, pp. 17–18): the
gauge transformation of the trivial `ℤ/2`-bundle `S¹ × ℤ/2 → S¹` over the circle given by left
translation by the generator in the fibre — the non-identity automorphism of the `ℤ/2`-bundle
over `S¹` with trivial holonomy (Freed, Figure 16 at `x = e`: `π₁(F_{S¹}, P)` is the centraliser
of the holonomy, here all of `ℤ/2`). -/
def gaugeCircle :
    PrincipalBundle.Hom (trivialBundle (Cyclic 2) Circle) (trivialBundle (Cyclic 2) Circle) :=
  leftMul (Cyclic 2) Circle (Cyclic.gen 2)

/-- The model is not the identity morphism. -/
theorem gaugeCircle_ne_id :
    gaugeCircle ≠ (𝟙 (trivialBundle (Cyclic 2) Circle) : PrincipalBundle.Hom _ _) :=
  leftMul_ne_id (Cyclic 2) Circle Cyclic.gen_two_ne_one

end QT.Witnesses.AlgebraicTopology.TQFT.FiniteGauge
