import Canon.CobordismGeneral.ClassifyingSpace
import Canon.HigherCat.Duals
import Canon.Lemmas.Links2.SimplicialSphere
import Canon.Published2.GammaMonoid
import Canon.Published2.GammaSpace.Bar

/-!
# Tests for the bar construction

* `bar_gammaSet_δ`: for the Γ-set of a commutative monoid the three faces of a triangle `(a, b)` are
  `b`, `a + b` and `a`, as in the nerve of the monoid.
* `classifyingSpace_eq`: the classifying space is that of the bar construction as a higher category.
* `inl_suspension_app_one`: the suspension of a vertex of `A⟨1⟩` is this vertex as an edge of the
  classifying space.
* `exists_iso_smash`: the suspension of `A⟨1⟩` is the smash product with the circle when `A⟨0⟩` is a
  point.
-/

namespace Published2.GammaSpace.BarSanity

universe u v w

open CategoryTheory Limits Simplicial Opposite MonoidalCategory CartesianMonoidalCategory HigherCat
open GammaMonoid

/-- For the Γ-set of a commutative monoid the faces of a triangle are as in the nerve. -/
theorem bar_gammaSet_δ {M : Type u} [AddCommMonoid M] (a : Fin 2 → M) :
    (bar (gammaSet.obj (AddCommMonCat.of M))).δ (0 : Fin 3) a = ![a 1] ∧
      (bar (gammaSet.obj (AddCommMonCat.of M))).δ (1 : Fin 3) a = ![a 0 + a 1] ∧
        (bar (gammaSet.obj (AddCommMonCat.of M))).δ (2 : Fin 3) a = ![a 0] := by
  have h : ∀ k : Fin 3, (bar (gammaSet.obj (AddCommMonCat.of M))).δ k a = fun j : Fin 1 ↦
      (if cutIndex (SimplexCategory.δ k).toOrderHom 1 = j.succ then a 0 else 0) +
        if cutIndex (SimplexCategory.δ k).toOrderHom 2 = j.succ then a 1 else 0 := fun k ↦
    funext fun j ↦ (Finset.sum_filter _ _).trans (Fin.sum_univ_two _)
  have h₀ : cutIndex (SimplexCategory.δ (0 : Fin 3)).toOrderHom 1 = 0 ∧
      cutIndex (SimplexCategory.δ (0 : Fin 3)).toOrderHom 2 = 1 := by decide
  have h₁ : cutIndex (SimplexCategory.δ (1 : Fin 3)).toOrderHom 1 = 1 ∧
      cutIndex (SimplexCategory.δ (1 : Fin 3)).toOrderHom 2 = 1 := by decide
  have h₂ : cutIndex (SimplexCategory.δ (2 : Fin 3)).toOrderHom 1 = 1 ∧
      cutIndex (SimplexCategory.δ (2 : Fin 3)).toOrderHom 2 = 0 := by decide
  refine ⟨(h 0).trans ?_, (h 1).trans ?_, (h 2).trans ?_⟩
  all_goals
    funext j
    obtain rfl : j = 0 := Fin.fin_one_eq_zero j
  · simp [h₀]
  · simp [h₁]
  · simp [h₂]

variable (A : SegalGamma ⥤ SSet.{u})

/-- The interval, as a simplex of itself, takes a simplex of `A⟨1⟩` to itself. -/
theorem inl_suspension_app_one (x : (A.obj (1 : ℕ)) _⦋1⦌) :
    (pushout.inl _ _ ≫ suspension A).app (op ⦋1⦌) (x, SSet.stdSimplex.objEquiv.symm (𝟙 _)) = x := by
  rw [suspension, pushout.inl_desc]
  change (A.map (SegalGamma.ofSimplex.map (𝟙 (op ⦋1⦌)))).app (op ⦋1⦌) x = x
  rw [SegalGamma.ofSimplex.map_id, A.map_id]
  rfl

/-- The base point of `A⟨1⟩`, for a Γ-space `A` whose value at `⟨0⟩` is a point. -/
def pointed (h : IsTerminal (A.obj (0 : ℕ))) : PointedSSet.{u} :=
  Under.mk (h.from (𝟙_ _) ≫ SimplicialObject.σ (bar A) (0 : Fin 1))

/-- When `A⟨0⟩` is a point, the suspension is the smash product of the pointed simplicial set `A⟨1⟩`
and the circle. -/
theorem exists_iso_smash (h : IsTerminal (A.obj (0 : ℕ))) :
    ∃ e : smashCircle A ≅ (PointedSSet.smash.obj (pointed A h, PointedSSet.circle)).right,
      pushout.inl _ _ ≫ e.hom =
        (A.obj (1 : ℕ) ◁ pushout.inl (SSet.boundary.{u} 1).ι (toUnit _)) ≫
          SimplicialSphere.toSmash (pointed A h) PointedSSet.circle := by
  have hi : IsIso (h.from (𝟙_ _)) := isIso_of_isTerminal isTerminalTensorUnit h _
  have h1 := SimplicialSphere.isQuotient_smash (SimplicialSphere.isQuotient_id (pointed A h))
    SimplicialSphere.isQuotient_circle
  have h2 : SSet.Subcomplex.range (pointed A h).hom =
      SSet.Subcomplex.range (SimplicialObject.σ (bar A) (0 : Fin 1)) :=
    (SSet.Subcomplex.range_comp (h.from (𝟙_ _)) _).trans
      ((congrArg (fun B : SSet.Subcomplex _ ↦ B.image _) (SSet.Subcomplex.range_eq_top _)).trans
        (SSet.Subcomplex.image_top _))
  rw [h2] at h1
  have h3 : IsPushout (collapsed A).ι (toUnit _) (pushout.inl _ ((collapsed A).ι ≫ toZero A))
      (h.from (𝟙_ _) ≫ pushout.inr _ _) :=
    (IsPushout.of_hasPushout (collapsed A).ι ((collapsed A).ι ≫ toZero A)).of_iso (Iso.refl _)
      (Iso.refl _) (asIso (h.from (𝟙_ _))).symm (Iso.refl _) (by simp) (toUnit_unique _ _) (by simp)
      (by simp)
  exact ⟨h3.isoIsPushout _ _ h1, (h3.inl_isoIsPushout_hom _ _ h1).trans
    (congrArg (· ≫ _) (id_tensorHom _ _))⟩

/-- The classifying space is that of the bar construction, as a higher category. -/
theorem classifyingSpace_eq :
    CobordismGeneral.classifyingDiagonal (deloopingSpace (n := 0) (A ⋙ Functor.const _)) =
      classifyingSpace A := by
  rfl

end Published2.GammaSpace.BarSanity
