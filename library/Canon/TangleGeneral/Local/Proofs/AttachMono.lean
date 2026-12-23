import Canon.TangleGeneral.Local.Proofs.Subdiagram
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Pullbacks

/-!
# Parts given by a base and cells

A base and cells attached to it form a part of a diagram when, off the boundaries of the cells,
the cells are injective and miss the base.

## Main results

* `TangleGeneral.Local.mono_pushout_desc`
-/

open CategoryTheory Limits Opposite Simplicial

noncomputable section

namespace TangleGeneral.Local

variable {k : ℕ} {A₀ A Q₀ Q : Diagram k}

/-- The map out of a base with cells attached is a monomorphism when the base is one and, off the
boundary, the cells are injective and miss the base. -/
theorem mono_pushout_desc {t : Q₀ ⟶ A₀} {l : Q₀ ⟶ Q} {g : A₀ ⟶ A} {f : Q ⟶ A} [Mono g]
    (w : t ≫ g = l ≫ f)
    (hinj : ∀ {d : (Fin k → SimplexCategory)ᵒᵖ} {n : SimplexCategoryᵒᵖ} (q q' : (Q.obj d).obj n),
      q ∉ Set.range ((l.app d).app n) → q' ∉ Set.range ((l.app d).app n) →
        (f.app d).app n q = (f.app d).app n q' → q = q')
    (hmiss : ∀ {d : (Fin k → SimplexCategory)ᵒᵖ} {n : SimplexCategoryᵒᵖ} (q : (Q.obj d).obj n)
      (a : (A₀.obj d).obj n), q ∉ Set.range ((l.app d).app n) →
        (f.app d).app n q ≠ (g.app d).app n a) :
    Mono (pushout.desc g f w) := by
  refine (NatTrans.mono_iff_mono_app _).2 fun d ↦ (NatTrans.mono_iff_mono_app _).2 fun n ↦
    (mono_iff_injective _).2 fun x y e ↦ ?_
  let F := (evaluation (Fin k → SimplexCategory)ᵒᵖ SSet.{0}).obj d ⋙
    (evaluation SimplexCategoryᵒᵖ (Type 0)).obj n
  have h := (IsPushout.of_hasPushout t l).map F
  have hl : ∀ a, ((pushout.desc g f w).app d).app n (F.map (pushout.inl t l) a) =
      (g.app d).app n a := fun a ↦
    ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app
      (pushout.inl_desc g f w) d) n) a
  have hr : ∀ a, ((pushout.desc g f w).app d).app n (F.map (pushout.inr t l) a) =
      (f.app d).app n a := fun a ↦
    ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app
      (pushout.inr_desc g f w) d) n) a
  rcases Types.eq_or_eq_of_isPushout' h x with ⟨a, rfl⟩ | ⟨q, rfl, hq⟩ <;>
    rcases Types.eq_or_eq_of_isPushout' h y with ⟨a', rfl⟩ | ⟨q', rfl, hq'⟩
  · have e' := ((hl a).symm.trans (e.trans (hl a')) :)
    exact congrArg _ ((mono_iff_injective ((g.app d).app n)).1 inferInstance e')
  · exact absurd ((hr q').symm.trans (e.symm.trans (hl a))) (hmiss q' a hq')
  · exact absurd ((hr q).symm.trans (e.trans (hl a'))) (hmiss q a' hq)
  · exact congrArg _ (hinj q q' hq hq' ((hr q).symm.trans (e.trans (hr q'))))

end TangleGeneral.Local
