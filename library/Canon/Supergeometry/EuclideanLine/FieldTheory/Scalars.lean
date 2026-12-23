/-
Families of vector spaces over the real or the complex numbers.
-/
import Canon.Supergeometry.ModuleSheaf
import Mathlib.Analysis.RCLike.Basic

/-!
# Families of complex vector spaces

A family of complex vector spaces over a real supermanifold is a family of real ones with a complex
structure: its sections may be multiplied by complex numbers.  The sections on an open set then form
a module over the complex functions.

## Main definitions

* `FurtherNotions.Scalars 𝕜 V`: the ways to make `V` a family of vector spaces over `𝕜`.
* `FurtherNotions.Scalars.IsTensor`: tensor products over the functions with values in `𝕜`.
* `FurtherNotions.Scalars.IsFreeOn`: families that are free on one section.
-/

open TopologicalSpace Supermanifold ModuleSheaf

noncomputable section

universe u

namespace FurtherNotions

variable {S' S : Supermanifold.{u}}

/-- A way to make the family `V` of real vector spaces one of vector spaces over `𝕜`, the real or
the complex numbers: a multiplication of its sections by numbers, which extends that by real ones
and is continuous, even and linear over the functions.  For the complex numbers this is a complex
structure on the family; for the real numbers there is exactly one.

See more: standard textbooks -/
@[ext]
structure Scalars (𝕜 : Type) [RCLike 𝕜] (V : ModuleSheaf S) where
  /-- The multiplication by numbers. -/
  app : ∀ U, 𝕜 →ₐ[ℝ] Module.End ℝ (V.sections U)
  continuous : ∀ U c, Continuous (app U c)
  natural : ∀ {U U' : Opens S.space} (h : U ≤ U') c x,
    app U c (V.restrict h x) = V.restrict h (app U' c x)
  app_smul : ∀ U c (a : S.functions U) x, app U c (a • x) = a • app U c x
  app_parity : ∀ U c x, app U c (V.parity U x) = V.parity U (app U c x)

namespace Scalars

variable {𝕜 : Type} [RCLike 𝕜] {V V' W : ModuleSheaf S}

/-- The multiplication by real numbers. -/
def real (V : ModuleSheaf S) : Scalars ℝ V where
  app _ := Algebra.ofId ℝ _
  continuous _ := continuous_const_smul
  natural h c x := (map_smul (V.restrict h) c x).symm
  app_smul _ c a x := smul_comm c a x
  app_parity U c x := (map_smul (V.parity U) c x).symm

/-- Real numbers multiply in only one way. -/
theorem app_real (s : Scalars ℝ V) {U : Opens S.space} (c : ℝ) (x : V.sections U) :
    s.app U c x = c • x :=
  LinearMap.congr_fun (AlgHom.congr_fun (Subsingleton.elim (s.app U) (Algebra.ofId ℝ _)) c) x

/-- Maps of families are linear over the real numbers. -/
theorem map_real {f : Supermanifold.Hom S' S} {V' : ModuleSheaf S'} (φ : Cohomomorphism f V V')
    (s : Scalars ℝ V) (s' : Scalars ℝ V') (U c) (x : V.sections U) :
    φ.app U (s.app U c x) = s'.app _ c (φ.app U x) := by
  rw [s.app_real, s'.app_real, ← algebraMap_smul (S.functions U) c x, φ.app_smul,
    ← algebraMap_smul (S'.functions (Opens.comap f.toContinuousMap U)) c (φ.app U x)]
  exact congrArg (· • φ.app U x) ((f.pullback U).toAlgHom.commutes c)

/-- Bilinear maps are linear over the real numbers. -/
theorem act_real (b : Bilinear V V' W) (s : Scalars ℝ V') (t : Scalars ℝ W) (U x c)
    (y : V'.sections U) : b.app U x (s.app U c y) = t.app U c (b.app U x y) := by
  rw [s.app_real, t.app_real, map_smul]

/-- An operator, which is linear over the functions, that is also linear over `𝕜`. -/
def IsLinear (s : Scalars 𝕜 V) (t : Scalars 𝕜 W) (L : Operator V W) : Prop :=
  ∀ U c x, L.app U (s.app U c x) = t.app U c (L.app U x)

/-- A bilinear map that is linear over `𝕜` in both arguments. -/
def IsBilinear (s : Scalars 𝕜 V) (s' : Scalars 𝕜 V') (t : Scalars 𝕜 W) (b : Bilinear V V' W) :
    Prop :=
  ∀ U c x y, b.app U (s.app U c x) y = t.app U c (b.app U x y) ∧
    b.app U x (s'.app U c y) = t.app U c (b.app U x y)

/-- The bilinear map `m` exhibits its target as the completed projective tensor product over the
functions with values in `𝕜`: it is linear over `𝕜` in both arguments, and every map of this kind
to a family of vector spaces over `𝕜` factors through it by exactly one linear operator.  This holds
exactly when, on every open set, the sections of the target are the completion of the projective
tensor product of the sections of `V` and `V'` modulo the relations that move functions and numbers
from one factor to the other (`FurtherNotions.Scalars.isTensor_iff_completedProjective`).  These sections
form a sheaf, so any two families have a tensor product
(`FurtherNotions.Scalars.exists_isTensor_completedProjective`).

See more: stolz-teichner-supersymmetric-field-theories p.33
See more: stolz-teichner-supersymmetric-field-theories p.53 -/
def IsTensor (s : Scalars 𝕜 V) (s' : Scalars 𝕜 V') (t : Scalars 𝕜 W) (m : Bilinear V V' W) : Prop :=
  s.IsBilinear s' t m ∧
    ∀ (W' : ModuleSheaf S) (t' : Scalars 𝕜 W') (b : Bilinear V V' W'), s.IsBilinear s' t' b →
      ∃! L : Operator W W', t.IsLinear t' L ∧ ∀ U x y, L.app U (m.app U x y) = b.app U x y

/-- A family of vector spaces over `𝕜` is free on the even global section `e`: linear operators from
it to families of vector spaces over `𝕜` are determined by their value at `e`, which is any even
section.  So its sections are the multiples of `e` by the functions with values in `𝕜`.

See more: standard textbooks -/
def IsFreeOn (s : Scalars 𝕜 V) (e : V.sections ⊤) : Prop :=
  V.parity ⊤ e = e ∧ ∀ (W : ModuleSheaf S) (t : Scalars 𝕜 W) (w : W.sections ⊤),
    W.parity ⊤ w = w → ∃! L : Operator V W, s.IsLinear t L ∧ L.app ⊤ e = w

end Scalars

end FurtherNotions

end
