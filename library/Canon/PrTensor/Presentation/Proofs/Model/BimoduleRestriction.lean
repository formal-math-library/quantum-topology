import Canon.Other.Proofs.Category.CocontinuousLinear
import Canon.Other.Proofs.HigherCategory.BraidedMorita.TensorCategory
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.BimoduleRestriction
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.BimoduleTransport

/-!
# Bimodule categories with cocontinuous actions

In the presentable setting the two actions of a bimodule category preserve small colimits in each
variable. This is kept when the actions are restricted along cocontinuous monoidal functors and
when the category is carried along an equivalence.
-/

open CategoryTheory Limits MonoidalCategory

namespace BraidedDualizability.TensModel

open Canon

universe w v u₁ u₂ u₃ u₄ u₅

section

variable (C : Type u₁) [Category.{v} C] [MonoidalCategory C]
  (D : Type u₂) [Category.{v} D] [MonoidalCategory D]
  (M : Type u₃) [Category.{v} M] [MonoidalLeftAction C M] [MonoidalRightAction D M]

/-- Both actions preserve small colimits in each variable. -/
class IsCocontinuousBimodule : Prop where
  preservesColimits_left (c : C) :
    PreservesColimitsOfSize.{v, v} (MonoidalLeftAction.actionLeft M c)
  preservesColimits_left' (m : M) :
    PreservesColimitsOfSize.{v, v} (MonoidalLeftAction.actionRight C m)
  preservesColimits_right (d : D) :
    PreservesColimitsOfSize.{v, v} (MonoidalRightAction.actionRight M d)
  preservesColimits_right' (m : M) :
    PreservesColimitsOfSize.{v, v} (MonoidalRightAction.actionLeft D m)

variable {k : Type w} [CommRing k] [Preadditive C] [Linear k C] [Preadditive D] [Linear k D]
  [Preadditive M] [Linear k M] [BimoduleCategory k C D M]

variable {C D M}

/-- A left action of a cocontinuous bimodule category by a fixed object is cocontinuous linear. -/
theorem isCocontinuousLinear_left [h : IsCocontinuousBimodule C D M] (c : C) :
    IsCocontinuousLinear k (MonoidalLeftAction.actionLeft M c) :=
  ⟨(BimoduleCategory.left_actionLeft (k := k) (D := D) c).additive,
    (BimoduleCategory.left_actionLeft (k := k) (D := D) c).linear, h.preservesColimits_left c⟩

/-- A left action of a cocontinuous bimodule category on a fixed object is cocontinuous linear. -/
theorem isCocontinuousLinear_left' [h : IsCocontinuousBimodule C D M] (m : M) :
    IsCocontinuousLinear k (MonoidalLeftAction.actionRight C m) :=
  ⟨(BimoduleCategory.left_actionRight (k := k) (D := D) m).additive,
    (BimoduleCategory.left_actionRight (k := k) (D := D) m).linear, h.preservesColimits_left' m⟩

/-- A right action of a cocontinuous bimodule category by a fixed object is cocontinuous linear. -/
theorem isCocontinuousLinear_right [h : IsCocontinuousBimodule C D M] (d : D) :
    IsCocontinuousLinear k (MonoidalRightAction.actionRight M d) :=
  ⟨(BimoduleCategory.right_actionRight (k := k) (C := C) d).additive,
    (BimoduleCategory.right_actionRight (k := k) (C := C) d).linear, h.preservesColimits_right d⟩

/-- A right action of a cocontinuous bimodule category on a fixed object is cocontinuous
linear. -/
theorem isCocontinuousLinear_right' [h : IsCocontinuousBimodule C D M] (m : M) :
    IsCocontinuousLinear k (MonoidalRightAction.actionLeft D m) :=
  ⟨(BimoduleCategory.right_actionLeft (k := k) (C := C) m).additive,
    (BimoduleCategory.right_actionLeft (k := k) (C := C) m).linear, h.preservesColimits_right' m⟩

end

instance {k : Type w} [CommRing k] {C D : TensorCat.{w, v, u₁} k} (M : TensorCatBimodule C D) :
    IsCocontinuousBimodule C.carrier D.carrier M.carrier :=
  ⟨M.preservesColimits_left, M.preservesColimits_left', M.preservesColimits_right,
    M.preservesColimits_right'⟩

variable {C : Type u₁} [Category.{v} C] [MonoidalCategory C]
  {D : Type u₂} [Category.{v} D] [MonoidalCategory D]
  {M : Type u₃} [Category.{v} M] [MonoidalLeftAction C M] [MonoidalRightAction D M]

/-- Restriction along cocontinuous monoidal functors keeps the actions cocontinuous. -/
theorem IsCocontinuousBimodule.restrict [h : IsCocontinuousBimodule C D M]
    {A : Type u₄} [Category.{v} A] [MonoidalCategory A] (J : A ⥤ C) [J.Monoidal]
    {B : Type u₅} [Category.{v} B] [MonoidalCategory B] (K : B ⥤ D) [K.Monoidal]
    [PreservesColimitsOfSize.{v, v} J] [PreservesColimitsOfSize.{v, v} K] :
    letI := restrictLeftAction J M
    letI := restrictRightAction K M
    IsCocontinuousBimodule A B M :=
  letI := restrictLeftAction J M
  letI := restrictRightAction K M
  { preservesColimits_left := fun a ↦ h.preservesColimits_left (J.obj a)
    preservesColimits_left' := fun m ↦
      have := h.preservesColimits_left' m
      inferInstanceAs (PreservesColimitsOfSize.{v, v}
        (J ⋙ MonoidalLeftAction.actionRight C m))
    preservesColimits_right := fun b ↦ h.preservesColimits_right (K.obj b)
    preservesColimits_right' := fun m ↦
      have := h.preservesColimits_right' m
      inferInstanceAs (PreservesColimitsOfSize.{v, v}
        (K ⋙ MonoidalRightAction.actionLeft D m)) }

/-- A bimodule category carried along an equivalence has cocontinuous actions. -/
theorem IsCocontinuousBimodule.ofEquivalence [h : IsCocontinuousBimodule C D M]
    {N : Type u₄} [Category.{v} N] (e : M ≌ N) :
    letI := leftActionOfEquivalence (C := C) e
    letI := rightActionOfEquivalence (C := D) e
    IsCocontinuousBimodule C D N :=
  letI := leftActionOfEquivalence (C := C) e
  letI := rightActionOfEquivalence (C := D) e
  { preservesColimits_left := fun c ↦
      have := h.preservesColimits_left c
      inferInstanceAs (PreservesColimitsOfSize.{v, v}
        ((e.inverse ⋙ MonoidalLeftAction.actionLeft M c) ⋙ e.functor))
    preservesColimits_left' := fun n ↦
      have := h.preservesColimits_left' (e.inverse.obj n)
      inferInstanceAs (PreservesColimitsOfSize.{v, v}
        (MonoidalLeftAction.actionRight C (e.inverse.obj n) ⋙ e.functor))
    preservesColimits_right := fun d ↦
      have := h.preservesColimits_right d
      inferInstanceAs (PreservesColimitsOfSize.{v, v}
        ((e.inverse ⋙ MonoidalRightAction.actionRight M d) ⋙ e.functor))
    preservesColimits_right' := fun n ↦
      have := h.preservesColimits_right' (e.inverse.obj n)
      inferInstanceAs (PreservesColimitsOfSize.{v, v}
        (MonoidalRightAction.actionLeft D (e.inverse.obj n) ⋙ e.functor)) }

end BraidedDualizability.TensModel
