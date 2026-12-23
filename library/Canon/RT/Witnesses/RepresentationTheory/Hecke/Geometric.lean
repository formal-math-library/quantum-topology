import Canon.RepresentationTheory.Hecke.Geometric
import Mathlib.CategoryTheory.ComposableArrows.Basic
import Mathlib.CategoryTheory.Abelian.FunctorCategory
import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Zero

open CategoryTheory Limits ZeroObject MonoidalCategory

noncomputable section

namespace RT.Witnesses.RepresentationTheory.Hecke.Geometric

/-- Weil sheaves on the point over `F_q` with `Λ = ℚ`: `ℚ`-vector spaces with a Frobenius. -/
abbrev PointSheaf : Type 1 := Rep.{0} ℚ (Multiplicative ℤ)

/-- Weil sheaves on `ℙ¹` constant along the Schubert cells `{∞}` (index `0`), `𝔸¹` (index `1`):
diagrams `A → B` (stalk at `∞` → generic stalk). -/
abbrev ProjectiveLineSheaf : Type 1 := Fin 2 ⥤ PointSheaf

/-- `i_{∞!} = i_{∞*}`: the skyscraper `V ↦ (V → 0)` at the closed cell `{∞}`. -/
def pushClosed : PointSheaf ⥤ ProjectiveLineSheaf where
  obj V := ComposableArrows.mk₁ (0 : V ⟶ 0)
  map φ := ComposableArrows.homMk₁ φ 0
  map_id _ := ComposableArrows.hom_ext₁ rfl ((isZero_zero _).eq_of_src _ _)
  map_comp _ _ := ComposableArrows.hom_ext₁ rfl ((isZero_zero _).eq_of_src _ _)

/-- `j_!`: the extension by zero `V ↦ (0 → V)` from the open cell `𝔸¹`. -/
def extendOpen : PointSheaf ⥤ ProjectiveLineSheaf where
  obj V := ComposableArrows.mk₁ (0 : (0 : PointSheaf) ⟶ V)
  map φ := ComposableArrows.homMk₁ 0 φ ((isZero_zero _).eq_of_src _ _)
  map_id _ := ComposableArrows.hom_ext₁ ((isZero_zero _).eq_of_src _ _) rfl
  map_comp _ _ := ComposableArrows.hom_ext₁ ((isZero_zero _).eq_of_src _ _) rfl

/-- `j_{w!}` for the Schubert cells `w = 0` (`{∞}`) and `w = 1` (`𝔸¹`). -/
def cellExtend : (w : Fin 2) → PointSheaf ⥤ ProjectiveLineSheaf
  | 0 => pushClosed
  | 1 => extendOpen

/-- `i_w^* j_{w!} ≅ 𝟭`. -/
def cellExtendRestrictIso (w : Fin 2) :
    cellExtend w ⋙ (evaluation (Fin 2) PointSheaf).obj w ≅ 𝟭 PointSheaf :=
  match w with
  | 0 => NatIso.ofComponents (fun _ => Iso.refl _) fun f =>
      (Category.comp_id f).trans (Category.id_comp f).symm
  | 1 => NatIso.ofComponents (fun _ => Iso.refl _) fun f =>
      (Category.comp_id f).trans (Category.id_comp f).symm

/-- `i_v^* j_{w!} = 0` for `v ≠ w`. -/
theorem isZero_cellExtend_restrict {v w : Fin 2} (h : v ≠ w) :
    IsZero (cellExtend w ⋙ (evaluation (Fin 2) PointSheaf).obj v) := by
  refine Functor.isZero _ fun V => ?_
  match v, w, h with
  | 0, 0, h => exact absurd rfl h
  | 0, 1, _ => exact isZero_zero PointSheaf
  | 1, 0, _ => exact isZero_zero PointSheaf
  | 1, 1, h => exact absurd rfl h

/-- A functor into `Fin 2 ⥤ PointSheaf` whose two stalks are each `𝟭` or zero is exact. -/
theorem exact_of_stalks (F : PointSheaf ⥤ ProjectiveLineSheaf)
    (h : ∀ d : Fin 2, Nonempty (F ⋙ (evaluation (Fin 2) PointSheaf).obj d ≅ 𝟭 PointSheaf) ∨
      IsZero (F ⋙ (evaluation (Fin 2) PointSheaf).obj d)) :
    PreservesFiniteLimits F ∧ PreservesFiniteColimits F := by
  constructor
  · refine preservesFiniteLimits_of_evaluation F fun d => ?_
    rcases h d with ⟨⟨e⟩⟩ | hz
    · exact preservesFiniteLimits_of_natIso e.symm
    · exact ⟨fun J _ _ => Functor.preservesLimitsOfShape_of_isZero _ hz J⟩
  · refine preservesFiniteColimits_of_evaluation F fun d => ?_
    rcases h d with ⟨⟨e⟩⟩ | hz
    · exact preservesFiniteColimits_of_natIso e.symm
    · exact ⟨fun J _ _ => Functor.preservesColimitsOfShape_of_isZero _ hz J⟩

/-- `j_{w!}` is exact. -/
theorem cellExtend_exact (w : Fin 2) :
    PreservesFiniteLimits (cellExtend w) ∧ PreservesFiniteColimits (cellExtend w) :=
  exact_of_stalks _ fun d => by
    by_cases h : d = w
    · subst h
      exact Or.inl ⟨cellExtendRestrictIso d⟩
    · exact Or.inr (isZero_cellExtend_restrict h)

end RT.Witnesses.RepresentationTheory.Hecke.Geometric

