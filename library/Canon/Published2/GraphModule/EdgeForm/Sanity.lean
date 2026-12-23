/-
Tests for the edge forms of an endofunctor with a cap.
-/
import Canon.Lemmas.TensorCat.EndScalar
import Canon.Lemmas.Links2.GraphModule
import Canon.Published2.GraphModule.EdgeForm
import Mathlib.Algebra.Category.ModuleCat.Biproducts
import Mathlib.CategoryTheory.Adjunction.Basic
import Mathlib.LinearAlgebra.BilinearMap

/-!
# Tests for the edge forms

* The form is bilinear, and it is non-degenerate when the cap is the counit of an adjunction of the
  functor with itself.
* For the endofunctor of a weighted graph it gives back the weights of the cap. Example: the graph
  with two vertices and an edge.
-/

namespace Published2.GraphModule.EdgeFormSanity

open CategoryTheory Limits
open scoped Graph

universe w v u

section General

variable (k : Type w) [Field k] {M : Type u} [Category.{v} M] [Preadditive M] [Linear k M]
  {F : M ⥤ M}

/-- Property. On an object with scalar endomorphisms the edge form is bilinear. -/
theorem exists_bilinear [F.Additive] [F.Linear k] (ε : F ⋙ F ⟶ 𝟭 M) {L L' : M}
    (hL : Function.Bijective (algebraMap k (End L))) :
    ∃ B : (L ⟶ F.obj L') →ₗ[k] (L' ⟶ F.obj L) →ₗ[k] k, ∀ f g, B f g = edgeForm k ε f g :=
  ⟨LinearMap.mk₂ k (edgeForm k ε)
    (fun f f' g => by
      rw [edgeForm, Preadditive.add_comp, TensorCat.endScalar_add hL, edgeForm, edgeForm])
    (fun r f g => by rw [edgeForm, Linear.smul_comp, TensorCat.endScalar_smul hL, edgeForm,
      smul_eq_mul])
    (fun f g g' => by
      rw [edgeForm, F.map_add, Preadditive.add_comp, Preadditive.comp_add,
        TensorCat.endScalar_add hL, edgeForm, edgeForm])
    fun r f g => by
      rw [edgeForm, F.map_smul, Linear.smul_comp, Linear.comp_smul, TensorCat.endScalar_smul hL,
        edgeForm, smul_eq_mul], fun _ _ => rfl⟩

/-- Property. If the cap is the counit of an adjunction of `F` with itself and non-zero morphisms to
`L` split, as for a simple object of a semisimple category, then the edge form is non-degenerate. -/
theorem exists_edgeForm_eq_one (adj : F ⊣ F) {L L' : M} (h0 : 𝟙 L ≠ 0)
    (hL : ∀ {X : M} (p : X ⟶ L), p ≠ 0 → ∃ s : L ⟶ X, s ≫ p = 𝟙 L) {g : L' ⟶ F.obj L}
    (hg : g ≠ 0) [F.PreservesZeroMorphisms] :
    ∃ f : L ⟶ F.obj L', edgeForm k adj.counit f g = 1 := by
  have hp : F.map g ≫ adj.counit.app L ≠ 0 := fun h => hg <| by
    apply (adj.homEquiv L' L).symm.injective
    rw [adj.homEquiv_counit, adj.homEquiv_counit, h, F.map_zero, zero_comp]
  obtain ⟨f, hf⟩ := hL _ hp
  exact ⟨f, (congrArg (TensorCat.endScalar k) hf).trans (TensorCat.endScalar_id k h0)⟩

end General

/-- Value. For the endofunctor of a graph the edge form gives back the forms of the cap: if `x` and
`y` are families concentrated at the vertices `i` and `j`, `f` goes along an edge `e` from `i` to
`j` and `g` along an edge `e'` from `j` to `i`, so that the two give the identity, then the value is
`b i j e e'`. -/
theorem edgeForm_cap {k : Type w} [Field k] {I E : Type*} {G : Graph I E}
    [∀ i, Finite (Σ j, Edges G i j)] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
    [HasFiniteBiproducts C] (b : ∀ i j, Matrix (Edges G i j) (Edges G j i) k)
    {x y : Discrete V(G) ⥤ C} {i j : V(G)} (e : Edges G i j) (e' : Edges G j i)
    (hx : 𝟙 (x.obj ⟨i⟩) ≠ 0) (hx' : ∀ l, l ≠ i → IsZero (x.obj ⟨l⟩))
    (f : x ⟶ (graphFunctor G).obj y) (g : y ⟶ (graphFunctor G).obj x)
    {p : x.obj ⟨i⟩ ⟶ y.obj ⟨j⟩} {q : y.obj ⟨j⟩ ⟶ x.obj ⟨i⟩} (hf : f.app ⟨i⟩ = p ≫ incl y e)
    (hg : g.app ⟨j⟩ = q ≫ incl x e') (hpq : p ≫ q = 𝟙 _) :
    edgeForm k (cap G b) f g = b i j e e' := by
  have h : f ≫ (graphFunctor G).map g ≫ (cap G b).app x = b i j e e' • 𝟙 x := by
    ext ⟨l⟩
    by_cases hl : l = i
    · subst hl
      have : Finite (Edges G j l) := .of_injective (Sigma.mk l) sigma_mk_injective
      have := Fintype.ofFinite (Edges G j l)
      classical
      let F (z : Discrete V(G) ⥤ C) (m : V(G)) : C := ⨁ fun s : Σ n, Edges G m n => z.obj ⟨s.1⟩
      let f' : x.obj ⟨l⟩ ⟶ F y l := f.app ⟨l⟩
      let g' (s : Σ n, Edges G l n) : y.obj ⟨s.1⟩ ⟶ F x s.1 := g.app ⟨s.1⟩
      change f' ≫ biproduct.map g' ≫ biproduct.desc (fun s => ∑ᶠ f, b l s.1 s.2 f • proj x f) =
        b l j e e' • 𝟙 (x.obj ⟨l⟩)
      have hf' : f' = p ≫ incl y e := hf
      have hg' : g' ⟨j, e⟩ = q ≫ incl x e' := hg
      rw [hf', Category.assoc, biproduct.ι_map_assoc, biproduct.ι_desc, hg', Category.assoc,
        reassoc_of% hpq, finsum_eq_sum_of_fintype, Preadditive.comp_sum]
      simp_rw [Linear.comp_smul, incl_comp_proj k]
      refine (Finset.sum_eq_single e' (fun f _ hf => ?_) fun h =>
        absurd (Finset.mem_univ _) h).trans ?_
      · rw [Matrix.one_apply_ne hf, zero_smul, smul_zero]
      · rw [Matrix.one_apply_eq, one_smul]
    · exact (hx' l hl).eq_of_tgt _ _
  rw [edgeForm, h, TensorCat.endScalar_smul_id]
  exact fun h => hx (congrArg (fun f => f.app ⟨i⟩) h)

/-- Example. For all vertices `i` and `j` of a graph, all edges `e` from `i` to `j` and `e'` from
`j` to `i` there are a rational line at `i`, one at `j` and maps `f` along `e` and `g` along `e'`,
for which the form has the coefficients of the cap on the two walks as its values. -/
theorem exists_edgeForm_cap_eq {I E : Type} {G : Graph I E} [∀ i, Finite (Σ j, Edges G i j)]
    {i j : V(G)} (e : Edges G i j) (e' : Edges G j i) :
    ∃ (x y : Discrete V(G) ⥤ ModuleCat.{0} ℚ) (f : x ⟶ (graphFunctor G).obj y)
      (g : y ⟶ (graphFunctor G).obj x), ∀ b : ∀ i j, Matrix (Edges G i j) (Edges G j i) ℚ,
        edgeForm ℚ (cap G b) f g = b i j e e' ∧ edgeForm ℚ (cap G b) g f = b j i e' e := by
  classical
  let x (i : V(G)) : Discrete V(G) ⥤ ModuleCat.{0} ℚ :=
    Discrete.functor fun l => ModuleCat.of ℚ (PLift (l = i) → ℚ)
  have hx (i l : V(G)) (h : l ≠ i) : IsZero ((x i).obj ⟨l⟩) := by
    have : IsEmpty (PLift (l = i)) := ⟨fun h' => h h'.1⟩
    exact ModuleCat.isZero_of_subsingleton (ModuleCat.of ℚ (PLift (l = i) → ℚ))
  have h0 (i : V(G)) : 𝟙 ((x i).obj ⟨i⟩) ≠ 0 := fun h =>
    one_ne_zero (α := ℚ) (congrFun (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom h)
      (1 : PLift (i = i) → ℚ)) ⟨rfl⟩)
  let p (i j : V(G)) : (x i).obj ⟨i⟩ ⟶ (x j).obj ⟨j⟩ :=
    ModuleCat.ofHom (LinearMap.pi fun _ => LinearMap.proj (⟨rfl⟩ : PLift (i = i)))
  have hp (i j : V(G)) : p i j ≫ p j i = 𝟙 _ := rfl
  let f {i j : V(G)} (e : Edges G i j) : x i ⟶ (graphFunctor G).obj (x j) :=
    Discrete.natTrans fun l => if h : l.as = i then
      eqToHom (by rw [← h]) ≫ p i j ≫ incl (x j) e ≫ eqToHom (by rw [← h]; rfl) else 0
  have hf {i j : V(G)} (e : Edges G i j) : (f e).app ⟨i⟩ = p i j ≫ incl (x j) e :=
    (dif_pos rfl).trans ((Category.id_comp _).trans (congrArg (p i j ≫ ·) (Category.comp_id _)))
  exact ⟨x i, x j, f e, f e', fun b =>
    ⟨edgeForm_cap b e e' (h0 i) (hx i) _ _ (hf e) (hf e') (hp i j),
      edgeForm_cap b e' e (h0 j) (hx j) _ _ (hf e') (hf e) (hp j i)⟩⟩

end Published2.GraphModule.EdgeFormSanity
