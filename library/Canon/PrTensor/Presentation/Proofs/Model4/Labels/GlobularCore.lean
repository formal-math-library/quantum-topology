import Canon.HigherCat.UnderlyingSegal

/-!
# The globular part of an uple simplicial space

A simplex of a level of an uple space is globular when all its restrictions to levels with a
`0` at some place are degenerate in all later places.  The globular simplices form a subspace,
natural in the space, and this subspace is strictly globular: split in the first direction its
level `0` is constant and all levels are strictly globular again.

## Main definitions and results

* `BraidedDualizability.BrTensModel.globularCore`, a functor with inclusion `globularInclusion`;
* `BraidedDualizability.BrTensModel.IsStrictlyGlobular`, `isStrictlyGlobular_globularCore`.
-/

universe u

noncomputable section

open CategoryTheory Simplicial Opposite
open HigherCat

namespace BraidedDualizability.BrTensModel

variable {n : ℕ}

/-- The endomorphism of a multi-index that is constant `0` after the place `i`. -/
def collapseAfter (i : Fin n) (k : Fin n → SimplexCategory) : k ⟶ k :=
  fun j => if i < j then SimplexCategory.const (k j) (k j) 0 else 𝟙 _

/-- All simplices of all levels with a `0` at a place are degenerate after that place. -/
def IsPointwiseGlobular (W : NUpleSimplicialSpace.{u} n) : Prop :=
  ∀ (i : Fin n) (k : Fin n → SimplexCategory), (k i).len = 0 →
    W.map (collapseAfter i k).op = 𝟙 _

/-- Strict globularity, one direction at a time: split in the first direction the level `0` is
constant, and all levels are strictly globular. -/
def IsStrictlyGlobular : {n : ℕ} → NUpleSimplicialSpace.{u} n → Prop
  | 0, _ => True
  | 1, _ => True
  | n + 2, W =>
    IsIso ((zeroDegeneracies (n + 1)).app (((splitFirst (n + 1)).obj W).obj (op ⦋0⦌))) ∧
      ∀ a, IsStrictlyGlobular (((splitFirst (n + 1)).obj W).obj a)

/-- A pointwise globular space is strictly globular. -/
theorem IsPointwiseGlobular.isStrictlyGlobular : ∀ {n : ℕ} {W : NUpleSimplicialSpace.{u} n},
    IsPointwiseGlobular W → IsStrictlyGlobular W
  | 0, _, _ => trivial
  | 1, _, _ => trivial
  | n + 2, W, h => by
    refine ⟨?_, fun a => IsPointwiseGlobular.isStrictlyGlobular fun i κ hi => ?_⟩
    · let c : ∀ κ : Fin (n + 1) → SimplexCategory,
          (consFunctor (n + 1)).obj (⦋0⦌, zeroIndex (n + 1)) ⟶ (consFunctor (n + 1)).obj (⦋0⦌, κ) :=
        fun κ => (consFunctor (n + 1)).map ((𝟙 ⦋0⦌, fun j => SimplexCategory.const ⦋0⦌ (κ j) 0) :
          ((⦋0⦌, zeroIndex (n + 1)) : SimplexCategory × (Fin (n + 1) → SimplexCategory)) ⟶ (⦋0⦌, κ))
      let d : ∀ κ : Fin (n + 1) → SimplexCategory,
          (consFunctor (n + 1)).obj (⦋0⦌, κ) ⟶ (consFunctor (n + 1)).obj (⦋0⦌, zeroIndex (n + 1)) :=
        fun κ => (consFunctor (n + 1)).map ((𝟙 ⦋0⦌, toZero κ) :
          ((⦋0⦌, κ) : SimplexCategory × (Fin (n + 1) → SimplexCategory)) ⟶ (⦋0⦌, zeroIndex (n + 1)))
      have h₁ : ∀ κ, c κ ≫ d κ = 𝟙 _ := fun κ => funext fun j => by
        induction j using Fin.cases with
        | zero => exact @Subsingleton.elim (⦋0⦌ ⟶ ⦋0⦌) _ _ _
        | succ j => exact @Subsingleton.elim (⦋0⦌ ⟶ ⦋0⦌) _ _ _
      have h₂ : ∀ κ, d κ ≫ c κ = collapseAfter 0 _ := fun κ => funext fun j => by
        induction j using Fin.cases with
        | zero =>
          exact @Subsingleton.elim (⦋0⦌ ⟶ ⦋0⦌) _ _ _
        | succ j => exact (SimplexCategory.const_comp _ _ _).trans (if_pos (Fin.succ_pos j)).symm
      have : ∀ κ, IsIso (((zeroDegeneracies (n + 1)).app
          (((splitFirst (n + 1)).obj W).obj (op ⦋0⦌))).app κ) := fun κ => by
        refine ⟨W.map (c κ.unop).op, ?_, ?_⟩
        · refine (W.map_comp _ _).symm.trans (Eq.trans ?_ (W.map_id _))
          exact congrArg W.map (Quiver.Hom.unop_inj (h₁ κ.unop))
        · refine (W.map_comp _ _).symm.trans (Eq.trans ?_ (h 0 _ rfl))
          exact congrArg W.map (Quiver.Hom.unop_inj (h₂ κ.unop))
      exact NatIso.isIso_of_isIso_app _
    · have e : (consFunctor (n + 1)).map ((𝟙 a.unop, collapseAfter i κ) :
          ((a.unop, κ) : SimplexCategory × (Fin (n + 1) → SimplexCategory)) ⟶ (a.unop, κ)) =
        collapseAfter i.succ _ := funext fun j => by
        induction j using Fin.cases with
        | zero => exact (if_neg (Nat.not_lt_zero _)).symm
        | succ j =>
          show (if i < j then _ else _) = if i.succ < j.succ then _ else _
          simp only [Fin.succ_lt_succ_iff]
          rfl
      exact (congrArg (fun t : _ ⟶ _ => W.map t.op) e).trans (h i.succ _ hi)

variable (X : NUpleSimplicialSpace.{u} n)

/-- The globular simplices of a level. -/
def globularSubcomplex (k : (Fin n → SimplexCategory)ᵒᵖ) : (X.obj k).Subcomplex where
  obj d := {σ | ∀ (i : Fin n) (j : Fin n → SimplexCategory) (f : j ⟶ k.unop), (j i).len = 0 →
    (X.map (collapseAfter i j).op).app d ((X.map f.op).app d σ) = (X.map f.op).app d σ}
  map {d d'} θ σ hσ i j f hj := by
    have e₁ := congrArg (fun t => (ConcreteCategory.hom t) σ) ((X.map f.op).naturality θ)
    have e₂ := congrArg (fun t => (ConcreteCategory.hom t) ((X.map f.op).app d σ))
      ((X.map (collapseAfter i j).op).naturality θ)
    simp only [ConcreteCategory.comp_apply] at e₁ e₂
    rw [e₁, e₂, hσ i j f hj]

theorem range_ι_comp_map_le {k k' : (Fin n → SimplexCategory)ᵒᵖ} (g : k ⟶ k') :
    SSet.Subcomplex.range ((globularSubcomplex X k).ι ≫ X.map g) ≤ globularSubcomplex X k' := by
  rintro d _ ⟨σ, rfl⟩ i j f hj
  have e : (X.map f.op).app d ((X.map g).app d σ.1) = (X.map (f ≫ g.unop).op).app d σ.1 :=
    (congrArg (fun t => (ConcreteCategory.hom (NatTrans.app t d)) σ.1)
      (X.map_comp g f.op)).symm
  exact (congrArg _ e).trans ((σ.2 i j (f ≫ g.unop) hj).trans e.symm)

/-- The globular part of an uple space. -/
def globularObj : NUpleSimplicialSpace.{u} n where
  obj k := globularSubcomplex X k
  map g := SSet.Subcomplex.lift _ (range_ι_comp_map_le X g)
  map_id k := (cancel_mono (globularSubcomplex X k).ι).1 (by simp)
  map_comp {a b c} g h := (cancel_mono (globularSubcomplex X c).ι).1 (by
    rw [SSet.Subcomplex.lift_ι, Category.assoc, SSet.Subcomplex.lift_ι,
      SSet.Subcomplex.lift_ι_assoc, Category.assoc, X.map_comp])

/-- The inclusion of the globular part. -/
def globularι : globularObj X ⟶ X where
  app k := (globularSubcomplex X k).ι
  naturality _ _ _ := rfl

/-- The globular part is pointwise globular. -/
theorem isPointwiseGlobular_globularObj : IsPointwiseGlobular (globularObj X) := fun i k hi =>
  (cancel_mono (globularSubcomplex X (op k)).ι).1 (by
    refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun σ => ?_)
    have h := σ.2 i k (𝟙 k) hi
    simp only [op_id, X.map_id] at h
    exact h)

variable {X} {Y : NUpleSimplicialSpace.{u} n}

/-- A map of uple spaces maps globular simplices to globular simplices. -/
theorem range_ι_comp_app_le (φ : X ⟶ Y) (k : (Fin n → SimplexCategory)ᵒᵖ) :
    SSet.Subcomplex.range ((globularSubcomplex X k).ι ≫ φ.app k) ≤ globularSubcomplex Y k := by
  rintro d _ ⟨σ, rfl⟩ i j f hj
  have e₁ := congrArg (fun t => (ConcreteCategory.hom (NatTrans.app t d)) σ.1) (φ.naturality f.op)
  have e₂ := congrArg (fun t => (ConcreteCategory.hom (NatTrans.app t d))
    ((X.map f.op).app d σ.1)) (φ.naturality (collapseAfter i j).op)
  exact (congrArg _ e₁.symm).trans (e₂.symm.trans ((congrArg _ (σ.2 i j f hj)).trans e₁))

/-- The globular part of a map. -/
def globularMap (φ : X ⟶ Y) : globularObj X ⟶ globularObj Y where
  app k := SSet.Subcomplex.lift _ (range_ι_comp_app_le φ k)
  naturality k k' g := (cancel_mono (globularSubcomplex Y k').ι).1 (by
    refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun σ => ?_)
    exact congrArg (fun t => (ConcreteCategory.hom (NatTrans.app t d)) σ.1) (φ.naturality g))

/-- The globular part, as a functor. -/
def globularCore : NUpleSimplicialSpace.{u} n ⥤ NUpleSimplicialSpace.{u} n where
  obj := globularObj
  map := globularMap
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The inclusion of the globular part, natural in the space. -/
def globularInclusion : globularCore (n := n) ⟶ 𝟭 (NUpleSimplicialSpace.{u} n) where
  app := globularι
  naturality _ _ _ := rfl

/-- The globular part is strictly globular. -/
theorem isStrictlyGlobular_globularCore (X : NUpleSimplicialSpace.{u} n) :
    IsStrictlyGlobular (globularCore.obj X) :=
  (isPointwiseGlobular_globularObj X).isStrictlyGlobular

end BraidedDualizability.BrTensModel

end
