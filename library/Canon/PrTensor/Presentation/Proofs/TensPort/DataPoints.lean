import Canon.PrTensor.Presentation.Proofs.Model4.Pipeline.Universe.Restrictions
import Canon.PrTensor.Presentation.Proofs.Model4.Pipeline.Universe.StringSpace

/-!
# Points of nerves of chains

Objects, arrows and composable pairs as points of the nerves of groupoids of chains, and the
restrictions of a diagram of strings on them.
-/

universe w

open CategoryTheory Simplicial Opposite

namespace BraidedDualizability.BrTensModel.Universe

open Canon Canon.MultiSimplicialSpace

section Chains

variable {A B : Cat.{w, w}}

/-- A chain as a point of the nerve of the groupoid of chains. -/
def chainPoint {c : ℕ} (x : ComposableArrows A c) : (coreNerve.{w}.obj (A, op ⦋c⦌)) _⦋0⦌ :=
  ComposableArrows.mk₀ (⟨x⟩ : Core (ComposableArrows A c))

/-- An object of a category as a chain of length zero. -/
abbrev objPoint (x : A) : (coreNerve.{w}.obj (A, op ⦋0⦌)) _⦋0⦌ :=
  chainPoint (ComposableArrows.mk₀ x)

/-- An arrow of a category as a chain of length one. -/
abbrev arrowPoint {x y : A} (u : x ⟶ y) : (coreNerve.{w}.obj (A, op ⦋1⦌)) _⦋0⦌ :=
  chainPoint (ComposableArrows.mk₁ u)

/-- Functors and operators act on chains as on their points. -/
theorem coreNerve_map_chainPoint {c c' : ℕ} (F : A ⟶ B)
    (θ : (⦋c'⦌ : SimplexCategory) ⟶ ⦋c⦌) (x : ComposableArrows A c) :
    (coreNerve.{w}.map (X := (A, op ⦋c⦌)) (Y := (B, op ⦋c'⦌)) (F, θ.op)).app (op ⦋0⦌)
        (chainPoint x) =
      chainPoint ((chainsFunctor F θ).obj x) :=
  ComposableArrows.ext₀ rfl

theorem coreNerve_map_objPoint (F : A ⟶ B) (θ : (⦋0⦌ : SimplexCategory) ⟶ ⦋0⦌) (x : A) :
    (coreNerve.{w}.map (X := (A, op ⦋0⦌)) (Y := (B, op ⦋0⦌)) (F, θ.op)).app (op ⦋0⦌) (objPoint x) =
      objPoint (F.toFunctor.obj x) :=
  (coreNerve_map_chainPoint F θ _).trans (congrArg chainPoint (ComposableArrows.ext₀ rfl))

/-- Arrows with equal ends that are equal give one point. -/
theorem arrowPoint_congr {x y x' y' : A} {u : x ⟶ y} {u' : x' ⟶ y'} (hx : x = x') (hy : y = y')
    (h : HEq u u') : arrowPoint u = arrowPoint u' := by
  subst hx hy
  rw [eq_of_heq h]

theorem arrowPoint_eq_id {x y z : A} {u : x ⟶ y} (hx : x = z) (hy : y = z) (h : HEq u (𝟙 x)) :
    arrowPoint u = arrowPoint (𝟙 z) :=
  arrowPoint_congr hx hy (h.trans (by subst hx; rfl))

theorem coreNerve_map_arrowPoint (F : A ⟶ B) (θ : (⦋1⦌ : SimplexCategory) ⟶ ⦋1⦌) (hθ : θ = 𝟙 _)
    {x y : A} (u : x ⟶ y) :
    (coreNerve.{w}.map (X := (A, op ⦋1⦌)) (Y := (B, op ⦋1⦌)) (F, θ.op)).app (op ⦋0⦌)
        (arrowPoint u) =
      arrowPoint (F.toFunctor.map u) := by
  subst hθ
  exact (coreNerve_map_chainPoint F (𝟙 _) _).trans
    (congrArg chainPoint (ComposableArrows.ext₁ rfl rfl (by
      refine Eq.trans ?_ (Eq.symm ((Category.id_comp _).trans (Category.comp_id _)))
      rfl)))

/-- The ends of an arrow. -/
theorem coreNerve_map_arrowPoint_end (F : A ⟶ B) (i : Fin 2) {x y : A} (u : x ⟶ y) :
    (coreNerve.{w}.map (X := (A, op ⦋1⦌)) (Y := (B, op ⦋0⦌))
      (F, (SimplexCategory.δ i).op)).app (op ⦋0⦌) (arrowPoint u) =
      objPoint (F.toFunctor.obj (![y, x] i)) :=
  (coreNerve_map_chainPoint F _ _).trans
    (congrArg chainPoint (ComposableArrows.ext₀ (by fin_cases i <;> rfl)))

/-- A degenerate arrow. -/
theorem coreNerve_map_objPoint_degenerate (F : A ⟶ B) (θ : (⦋1⦌ : SimplexCategory) ⟶ ⦋0⦌)
    (x : A) :
    (coreNerve.{w}.map (X := (A, op ⦋0⦌)) (Y := (B, op ⦋1⦌)) (F, θ.op)).app (op ⦋0⦌) (objPoint x) =
      arrowPoint (𝟙 (F.toFunctor.obj x)) :=
  (coreNerve_map_chainPoint F θ _).trans
    (congrArg chainPoint (ComposableArrows.ext₁ rfl rfl (by
      refine Eq.trans ?_ (Eq.symm ((Category.id_comp _).trans (Category.comp_id _)))
      exact F.toFunctor.map_id x)))

/-- Two composable arrows of a category as a chain of length two. -/
abbrev pairPoint {x y z : A} (u : x ⟶ y) (v : y ⟶ z) : (coreNerve.{w}.obj (A, op ⦋2⦌)) _⦋0⦌ :=
  chainPoint (ComposableArrows.mk₂ u v)

theorem coreNerve_map_pairPoint (F : A ⟶ B) {x y z : A} (u : x ⟶ y) (v : y ⟶ z) :
    (coreNerve.{w}.map (X := (A, op ⦋2⦌)) (Y := (B, op ⦋2⦌))
      (F, (𝟙 (⦋2⦌ : SimplexCategory)).op)).app (op ⦋0⦌) (pairPoint u v) =
      pairPoint (F.toFunctor.map u) (F.toFunctor.map v) :=
  (coreNerve_map_chainPoint F (𝟙 _) _).trans
    (congrArg chainPoint (ComposableArrows.ext₂ rfl rfl rfl
      (by refine Eq.trans ?_ (Eq.symm ((Category.id_comp _).trans (Category.comp_id _))); rfl)
      (by refine Eq.trans ?_ (Eq.symm ((Category.id_comp _).trans (Category.comp_id _))); rfl)))

theorem coreNerve_map_objPoint_pair (F : A ⟶ B) (θ : (⦋2⦌ : SimplexCategory) ⟶ ⦋0⦌) (x : A) :
    (coreNerve.{w}.map (X := (A, op ⦋0⦌)) (Y := (B, op ⦋2⦌)) (F, θ.op)).app (op ⦋0⦌) (objPoint x) =
      pairPoint (𝟙 (F.toFunctor.obj x)) (𝟙 (F.toFunctor.obj x)) :=
  (coreNerve_map_chainPoint F θ _).trans
    (congrArg chainPoint (ComposableArrows.ext₂ rfl rfl rfl
      (by refine Eq.trans ?_ (Eq.symm ((Category.id_comp _).trans (Category.comp_id _)))
          exact F.toFunctor.map_id x)
      (by refine Eq.trans ?_ (Eq.symm ((Category.id_comp _).trans (Category.comp_id _)))
          exact F.toFunctor.map_id x)))

theorem pairPoint_eq_id {x y z w : A} {u : x ⟶ y} {v : y ⟶ z} (hx : x = w) (hy : y = w)
    (hz : z = w) (hu : HEq u (𝟙 x)) (hv : HEq v (𝟙 y)) :
    pairPoint u v = pairPoint (𝟙 w) (𝟙 w) := by
  subst hx hy hz
  rw [eq_of_heq hu, eq_of_heq hv]

theorem coreNerve_map_pairPoint_face (F : A ⟶ B) {x y z : A} (u : x ⟶ y) (v : y ⟶ z) :
    (coreNerve.{w}.map (X := (A, op ⦋2⦌)) (Y := (B, op ⦋1⦌))
      (F, (SimplexCategory.δ 2).op)).app (op ⦋0⦌) (pairPoint u v) =
        arrowPoint (F.toFunctor.map u) ∧
    (coreNerve.{w}.map (X := (A, op ⦋2⦌)) (Y := (B, op ⦋1⦌))
      (F, (SimplexCategory.δ 0).op)).app (op ⦋0⦌) (pairPoint u v) =
        arrowPoint (F.toFunctor.map v) ∧
    (coreNerve.{w}.map (X := (A, op ⦋2⦌)) (Y := (B, op ⦋1⦌))
      (F, (SimplexCategory.δ 1).op)).app (op ⦋0⦌) (pairPoint u v) =
        arrowPoint (F.toFunctor.map (u ≫ v)) := by
  refine ⟨?_, ?_, ?_⟩
  all_goals
    exact (coreNerve_map_chainPoint F _ _).trans (congrArg chainPoint
      (ComposableArrows.ext₁ rfl rfl
        (by refine Eq.trans ?_ (Eq.symm ((Category.id_comp _).trans (Category.comp_id _))); rfl)))

end Chains

namespace TensorMoritaDiagram

variable (P : TensorMoritaDiagram.{w})

/-- Restriction along maps in the three variables of the diagram. -/
abbrev restr {m m' a a' b b' : ℕ} (γ : SegalGamma.mk m ⟶ SegalGamma.mk m')
    (f : (⦋a'⦌ : SimplexCategory) ⟶ ⦋a⦌) (g : (⦋b'⦌ : SimplexCategory) ⟶ ⦋b⦌) :
    P.cat m a b ⥤ P.cat m' a' b' :=
  (P.map (X := (SegalGamma.mk m, op ⦋a⦌, op ⦋b⦌)) (Y := (SegalGamma.mk m', op ⦋a'⦌, op ⦋b'⦌))
    (γ, f.op, g.op)).toFunctor

variable {P}

theorem restr_congr {m m' a a' b b' : ℕ} (γ : SegalGamma.mk m ⟶ SegalGamma.mk m')
    {f f' : (⦋a'⦌ : SimplexCategory) ⟶ ⦋a⦌} (hf : f = f')
    {g g' : (⦋b'⦌ : SimplexCategory) ⟶ ⦋b⦌} (hg : g = g') :
    P.restr γ f g = P.restr γ f' g' := by
  subst hf hg
  rfl

theorem restr_id {m a b : ℕ} : P.restr (𝟙 _) (𝟙 (⦋a⦌ : SimplexCategory)) (𝟙 (⦋b⦌ : SimplexCategory))
    = 𝟭 (P.cat m a b) :=
  congrArg Cat.Hom.toFunctor (P.map_id _)

theorem restr_zero_obj {m : ℕ} (f g : (⦋0⦌ : SimplexCategory) ⟶ ⦋0⦌) (x : P.cat m 0 0) :
    (P.restr (𝟙 _) f g).obj x = x := by
  rw [restr_congr _ (Subsingleton.elim f (𝟙 _)) (Subsingleton.elim g (𝟙 _)), restr_id]
  rfl

theorem restr_comp {m m' m'' a a' a'' b b' b'' : ℕ} (γ : SegalGamma.mk m ⟶ SegalGamma.mk m')
    (γ' : SegalGamma.mk m' ⟶ SegalGamma.mk m'') (f : (⦋a'⦌ : SimplexCategory) ⟶ ⦋a⦌)
    (f' : (⦋a''⦌ : SimplexCategory) ⟶ ⦋a'⦌) (g : (⦋b'⦌ : SimplexCategory) ⟶ ⦋b⦌)
    (g' : (⦋b''⦌ : SimplexCategory) ⟶ ⦋b'⦌) :
    P.restr γ f g ⋙ P.restr γ' f' g' = P.restr (γ ≫ γ') (f' ≫ f) (g' ≫ g) :=
  (congrArg Cat.Hom.toFunctor (P.map_comp _ _)).symm

theorem restrA_restrB {m a a' b b' : ℕ} (f : (⦋a'⦌ : SimplexCategory) ⟶ ⦋a⦌)
    (g : (⦋b'⦌ : SimplexCategory) ⟶ ⦋b⦌) :
    P.restrA m f b ⋙ P.restrB m a' g = P.restrB m a g ⋙ P.restrA m f b' :=
  (restr_comp _ _ _ _ _ _).trans (((restr_congr _ (by simp) (by simp)).trans
    (restr_comp _ _ _ _ _ _).symm))

theorem map_heq {C D : Type w} [Category C] [Category D] (F : C ⥤ D) {x y x' y' : C} {u : x ⟶ y}
    {u' : x' ⟶ y'} (hx : x = x') (hy : y = y') (h : HEq u u') : HEq (F.map u) (F.map u') := by
  subst hx hy
  rw [eq_of_heq h]

theorem id_heq {C : Type w} [Category C] {x y : C} (h : x = y) : HEq (𝟙 x) (𝟙 y) := by
  subst h
  rfl

/-- A morphism of strings of length two is an identity when both edges are. -/
theorem heq_id_of_edges {C : SimplexCategoryᵒᵖ ⥤ Cat.{w, w}} (hC : IsStringColumn C)
    {x y : C.obj (op ⦋2⦌)} (e : x = y) (u : x ⟶ y)
    (h₂ : HEq ((restrictFunctor C (SimplexCategory.δ 2)).map u)
      (𝟙 ((restrictFunctor C (SimplexCategory.δ 2)).obj x)))
    (h₀ : HEq ((restrictFunctor C (SimplexCategory.δ 0)).map u)
      (𝟙 ((restrictFunctor C (SimplexCategory.δ 0)).obj x))) : HEq u (𝟙 x) := by
  subst e
  have e₂ : (SimplicialSpace.frontIncl 1 1 : (⦋1⦌ : SimplexCategory) ⟶ ⦋2⦌) =
      SimplexCategory.δ 2 := by ext i; fin_cases i <;> rfl
  have e₀ : (SimplicialSpace.backIncl 1 1 : (⦋1⦌ : SimplexCategory) ⟶ ⦋2⦌) =
      SimplexCategory.δ 0 := by ext i; fin_cases i <;> rfl
  refine heq_of_eq (hC.hom_ext u (𝟙 x) ?_ ?_)
  · rw [e₂, eq_of_heq h₂, CategoryTheory.Functor.map_id]
  · rw [e₀, eq_of_heq h₀, CategoryTheory.Functor.map_id]

theorem restr_point_obj {a b : ℕ} {m : ℕ} (f f' : (⦋a⦌ : SimplexCategory) ⟶ ⦋0⦌)
    (g g' : (⦋b⦌ : SimplexCategory) ⟶ ⦋0⦌) (x : P.cat m 0 0) :
    (P.restr (𝟙 _) f g).obj x = (P.restr (𝟙 _) f' g').obj x := by
  rw [restr_congr _ (Subsingleton.elim f f') (Subsingleton.elim g g')]

theorem restr_edge_obj {m a : ℕ} (f : (⦋a⦌ : SimplexCategory) ⟶ ⦋a⦌) (hf : f = 𝟙 _)
    (g : (⦋0⦌ : SimplexCategory) ⟶ ⦋0⦌) (x : P.cat m a 0) :
    (P.restr (𝟙 _) f g).obj x = x := by
  rw [restr_congr _ hf (Subsingleton.elim g (𝟙 _)), restr_id]
  rfl

end TensorMoritaDiagram

end BraidedDualizability.BrTensModel.Universe
