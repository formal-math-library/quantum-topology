import Canon.Other.Proofs.HigherCategory.SegalSpace.IteratedCells
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.LabelledNerve
import Canon.PrTensor.Presentation.Proofs.Model4.Labels.Diagram
import Canon.PrTensor.Presentation.Proofs.Model4.Pipeline.Points

/-!
# Chains of length zero, one and two as points of strings of grids

The cells of cell data become vertices of the spaces of strings of grids: objects are chains of
length zero, morphisms of length one, composable pairs of length two. This file computes the
restrictions of such chains and of restriction functors of a diagram in four variables.

## Main definitions

* `BraidedDualizability.BrTensModel.objChain`, `arrowChain`, `pairChain`: the vertices;
* `GridDiagram.restr`: restriction in all four variables.
-/

universe w

noncomputable section

open CategoryTheory Simplicial Opposite

namespace BraidedDualizability.BrTensModel

open Universe

section Chains

variable {A B : Cat.{w, w}}

/-- A chain as a vertex of the nerve of the groupoid of chains. -/
def chainVertex {c : ℕ} (x : ComposableArrows A c) : (coreNerve.{w}.obj (A, op ⦋c⦌)) _⦋0⦌ :=
  ComposableArrows.mk₀ (⟨x⟩ : Core (ComposableArrows A c))

/-- An object of a category as a chain of length zero. -/
abbrev objChain (x : A) : (coreNerve.{w}.obj (A, op ⦋0⦌)) _⦋0⦌ :=
  chainVertex (ComposableArrows.mk₀ x)

/-- A morphism of a category as a chain of length one. -/
abbrev arrowChain {x y : A} (u : x ⟶ y) : (coreNerve.{w}.obj (A, op ⦋1⦌)) _⦋0⦌ :=
  chainVertex (ComposableArrows.mk₁ u)

/-- Two composable morphisms of a category as a chain of length two. -/
abbrev pairChain {x y z : A} (u : x ⟶ y) (v : y ⟶ z) : (coreNerve.{w}.obj (A, op ⦋2⦌)) _⦋0⦌ :=
  chainVertex (ComposableArrows.mk₂ u v)

/-- Functors and operators act on chains as on their vertices. -/
theorem coreNerve_map_chainVertex {c c' : ℕ} (F : A ⟶ B)
    (θ : (⦋c'⦌ : SimplexCategory) ⟶ ⦋c⦌) (x : ComposableArrows A c) :
    (coreNerve.{w}.map (X := (A, op ⦋c⦌)) (Y := (B, op ⦋c'⦌)) (F, θ.op)).app (op ⦋0⦌)
        (chainVertex x) =
      chainVertex ((Universe.chainsFunctor F θ).obj x) :=
  ComposableArrows.ext₀ rfl

/-- A functor acts on objects as chains. -/
theorem coreNerve_map_objChain (F : A ⟶ B) (θ : (⦋0⦌ : SimplexCategory) ⟶ ⦋0⦌) (x : A) :
    (coreNerve.{w}.map (X := (A, op ⦋0⦌)) (Y := (B, op ⦋0⦌)) (F, θ.op)).app (op ⦋0⦌)
        (objChain x) =
      objChain (F.toFunctor.obj x) :=
  (coreNerve_map_chainVertex F θ _).trans (congrArg chainVertex (ComposableArrows.ext₀ rfl))

/-- Equal morphisms with equal ends give one vertex. -/
theorem arrowChain_congr {x y x' y' : A} {u : x ⟶ y} {u' : x' ⟶ y'} (hx : x = x') (hy : y = y')
    (h : HEq u u') : arrowChain u = arrowChain u' := by
  subst hx hy
  rw [eq_of_heq h]

/-- A morphism that is an identity up to equal ends gives the vertex of the identity. -/
theorem arrowChain_eq_id {x y z : A} {u : x ⟶ y} (hx : x = z) (hy : y = z)
    (h : ∃ e : x = y, u = eqToHom e) : arrowChain u = arrowChain (𝟙 z) := by
  obtain ⟨e, rfl⟩ := h
  subst hy e
  rfl

/-- A functor acts on morphisms as chains. -/
theorem coreNerve_map_arrowChain (F : A ⟶ B) (θ : (⦋1⦌ : SimplexCategory) ⟶ ⦋1⦌) (hθ : θ = 𝟙 _)
    {x y : A} (u : x ⟶ y) :
    (coreNerve.{w}.map (X := (A, op ⦋1⦌)) (Y := (B, op ⦋1⦌)) (F, θ.op)).app (op ⦋0⦌)
        (arrowChain u) =
      arrowChain (F.toFunctor.map u) := by
  subst hθ
  exact (coreNerve_map_chainVertex F (𝟙 _) _).trans
    (congrArg chainVertex (ComposableArrows.ext₁ rfl rfl (by
      refine Eq.trans ?_ (Eq.symm ((Category.id_comp _).trans (Category.comp_id _)))
      rfl)))

/-- The ends of a morphism as a chain. -/
theorem coreNerve_map_arrowChain_end (F : A ⟶ B) (i : Fin 2) {x y : A} (u : x ⟶ y) :
    (coreNerve.{w}.map (X := (A, op ⦋1⦌)) (Y := (B, op ⦋0⦌))
      (F, (SimplexCategory.δ i).op)).app (op ⦋0⦌) (arrowChain u) =
      objChain (F.toFunctor.obj (![y, x] i)) :=
  (coreNerve_map_chainVertex F _ _).trans
    (congrArg chainVertex (ComposableArrows.ext₀ (by fin_cases i <;> rfl)))

/-- A degenerate chain of length one is an identity. -/
theorem coreNerve_map_objChain_degenerate (F : A ⟶ B) (θ : (⦋1⦌ : SimplexCategory) ⟶ ⦋0⦌)
    (x : A) :
    (coreNerve.{w}.map (X := (A, op ⦋0⦌)) (Y := (B, op ⦋1⦌)) (F, θ.op)).app (op ⦋0⦌)
        (objChain x) =
      arrowChain (𝟙 (F.toFunctor.obj x)) :=
  (coreNerve_map_chainVertex F θ _).trans
    (congrArg chainVertex (ComposableArrows.ext₁ rfl rfl (by
      refine Eq.trans ?_ (Eq.symm ((Category.id_comp _).trans (Category.comp_id _)))
      exact F.toFunctor.map_id x)))

/-- A functor acts on pairs of morphisms as chains. -/
theorem coreNerve_map_pairChain (F : A ⟶ B) {x y z : A} (u : x ⟶ y) (v : y ⟶ z) :
    (coreNerve.{w}.map (X := (A, op ⦋2⦌)) (Y := (B, op ⦋2⦌))
      (F, (𝟙 (⦋2⦌ : SimplexCategory)).op)).app (op ⦋0⦌) (pairChain u v) =
      pairChain (F.toFunctor.map u) (F.toFunctor.map v) :=
  (coreNerve_map_chainVertex F (𝟙 _) _).trans
    (congrArg chainVertex (ComposableArrows.ext₂ rfl rfl rfl
      (by refine Eq.trans ?_ (Eq.symm ((Category.id_comp _).trans (Category.comp_id _))); rfl)
      (by refine Eq.trans ?_ (Eq.symm ((Category.id_comp _).trans (Category.comp_id _))); rfl)))

/-- A degenerate chain of length two consists of identities. -/
theorem coreNerve_map_objChain_pair (F : A ⟶ B) (θ : (⦋2⦌ : SimplexCategory) ⟶ ⦋0⦌) (x : A) :
    (coreNerve.{w}.map (X := (A, op ⦋0⦌)) (Y := (B, op ⦋2⦌)) (F, θ.op)).app (op ⦋0⦌)
        (objChain x) =
      pairChain (𝟙 (F.toFunctor.obj x)) (𝟙 (F.toFunctor.obj x)) :=
  (coreNerve_map_chainVertex F θ _).trans
    (congrArg chainVertex (ComposableArrows.ext₂ rfl rfl rfl
      (by refine Eq.trans ?_ (Eq.symm ((Category.id_comp _).trans (Category.comp_id _)))
          exact F.toFunctor.map_id x)
      (by refine Eq.trans ?_ (Eq.symm ((Category.id_comp _).trans (Category.comp_id _)))
          exact F.toFunctor.map_id x)))

/-- A pair of identities up to equal ends gives the vertex of the identity pair. -/
theorem pairChain_eq_id {x y z w' : A} {u : x ⟶ y} {v : y ⟶ z} (hz : z = w')
    (hu : ∃ e : x = y, u = eqToHom e) (hv : ∃ e : y = z, v = eqToHom e) :
    pairChain u v = pairChain (𝟙 w') (𝟙 w') := by
  obtain ⟨e, rfl⟩ := hu
  obtain ⟨e', rfl⟩ := hv
  subst hz e' e
  rfl

/-- The faces of a pair of morphisms as a chain. -/
theorem coreNerve_map_pairChain_face (F : A ⟶ B) {x y z : A} (u : x ⟶ y) (v : y ⟶ z) :
    (coreNerve.{w}.map (X := (A, op ⦋2⦌)) (Y := (B, op ⦋1⦌))
      (F, (SimplexCategory.δ 2).op)).app (op ⦋0⦌) (pairChain u v) =
        arrowChain (F.toFunctor.map u) ∧
    (coreNerve.{w}.map (X := (A, op ⦋2⦌)) (Y := (B, op ⦋1⦌))
      (F, (SimplexCategory.δ 0).op)).app (op ⦋0⦌) (pairChain u v) =
        arrowChain (F.toFunctor.map v) ∧
    (coreNerve.{w}.map (X := (A, op ⦋2⦌)) (Y := (B, op ⦋1⦌))
      (F, (SimplexCategory.δ 1).op)).app (op ⦋0⦌) (pairChain u v) =
        arrowChain (F.toFunctor.map (u ≫ v)) := by
  refine ⟨?_, ?_, ?_⟩
  all_goals
    exact (coreNerve_map_chainVertex F _ _).trans (congrArg chainVertex
      (ComposableArrows.ext₁ rfl rfl
        (by refine Eq.trans ?_ (Eq.symm ((Category.id_comp _).trans (Category.comp_id _))); rfl)))

/-- A functor carrying a morphism to an identity up to equal ends does so on its chain. -/
theorem mk₁_map_eqToHom (F : A ⟶ B) {x y : A} (u : x ⟶ y)
    (h : ∃ e, F.toFunctor.map u = eqToHom e) {i j : Fin 2} (f : i ⟶ j) :
    ∃ e, F.toFunctor.map ((ComposableArrows.mk₁ u).map f) = eqToHom e := by
  fin_cases i <;> fin_cases j
  exacts [⟨rfl, F.toFunctor.map_id x⟩, h, absurd (leOfHom f) (by decide),
    ⟨rfl, F.toFunctor.map_id y⟩]

/-- A functor carrying two composable morphisms to identities up to equal ends does so on their
chain. -/
theorem mk₂_map_eqToHom (F : A ⟶ B) {x y z : A} (u : x ⟶ y) (v : y ⟶ z)
    (hu : ∃ e, F.toFunctor.map u = eqToHom e) (hv : ∃ e, F.toFunctor.map v = eqToHom e)
    {i j : Fin 3} (f : i ⟶ j) :
    ∃ e, F.toFunctor.map ((ComposableArrows.mk₂ u v).map f) = eqToHom e := by
  obtain ⟨e, he⟩ := hu
  obtain ⟨e', he'⟩ := hv
  fin_cases i <;> fin_cases j
  exacts [⟨rfl, F.toFunctor.map_id x⟩, ⟨e, he⟩,
    ⟨e.trans e', (F.toFunctor.map_comp u v).trans
      ((congrArg₂ CategoryStruct.comp he he').trans (eqToHom_trans e e'))⟩,
    absurd (leOfHom f) (by decide), ⟨rfl, F.toFunctor.map_id y⟩, ⟨e', he'⟩,
    absurd (leOfHom f) (by decide), absurd (leOfHom f) (by decide),
    ⟨rfl, F.toFunctor.map_id z⟩]

/-- A chain of identities is the constant chain on its first object. -/
theorem chainsFunctor_first {c c' : ℕ} {F F' : A ⟶ B} (hF : F' = F)
    (θ : (⦋c'⦌ : SimplexCategory) ⟶ ⦋c⦌) (x : ComposableArrows A c)
    (h : ∀ {i j : Fin (c + 1)} (f : i ⟶ j),
      ∃ e, F.toFunctor.map (x.map f) = eqToHom e) :
    (Universe.chainsFunctor F' (SimplexCategory.const ⦋c'⦌ ⦋c'⦌ 0 ≫ θ)).obj x =
      (Universe.chainsFunctor F θ).obj x := by
  subst hF
  refine CategoryTheory.Functor.ext
    (fun i ↦ (h (homOfLE (θ.toOrderHom.monotone (Fin.zero_le i)))).1) fun i j f ↦ ?_
  obtain ⟨e, he⟩ := h (homOfLE (θ.toOrderHom.monotone (leOfHom f)))
  obtain ⟨e', he'⟩ :=
    h (homOfLE (θ.toOrderHom.monotone (le_refl (0 : Fin (c' + 1)))))
  refine he'.trans (Eq.trans ?_ (congrArg (fun z ↦ _ ≫ z ≫ _) he).symm)
  exact ((congrArg (fun z ↦ _ ≫ z) (eqToHom_trans _ _)).trans (eqToHom_trans _ _)).symm

end Chains

namespace GridDiagram

variable {G : GridDiagram.{w}}

variable (G) in
/-- Restriction along maps in all four variables of a diagram. -/
abbrev restr {m m' p p' q q' l l' : ℕ} (γ : Canon.SegalGamma.mk m ⟶ Canon.SegalGamma.mk m')
    (f : (⦋p'⦌ : SimplexCategory) ⟶ ⦋p⦌) (g : (⦋q'⦌ : SimplexCategory) ⟶ ⦋q⦌)
    (h : (⦋l'⦌ : SimplexCategory) ⟶ ⦋l⦌) : G.cat m p q l ⥤ G.cat m' p' q' l' :=
  (G.map (X := (Canon.SegalGamma.mk m, op ⦋p⦌, op ⦋q⦌, op ⦋l⦌))
    (Y := (Canon.SegalGamma.mk m', op ⦋p'⦌, op ⦋q'⦌, op ⦋l'⦌)) (γ, f.op, g.op, h.op)).toFunctor

variable {m m' m'' p p' p'' q q' q'' l l' l'' : ℕ}

/-- Restrictions along equal maps are equal. -/
theorem restr_congr (γ : Canon.SegalGamma.mk m ⟶ Canon.SegalGamma.mk m')
    {f f' : (⦋p'⦌ : SimplexCategory) ⟶ ⦋p⦌} (hf : f = f')
    {g g' : (⦋q'⦌ : SimplexCategory) ⟶ ⦋q⦌} (hg : g = g')
    {h h' : (⦋l'⦌ : SimplexCategory) ⟶ ⦋l⦌} (hh : h = h') :
    G.restr γ f g h = G.restr γ f' g' h' := by
  subst hf hg hh
  rfl

/-- Restriction along identities is the identity. -/
theorem restr_id : G.restr (𝟙 _) (𝟙 (⦋p⦌ : SimplexCategory)) (𝟙 (⦋q⦌ : SimplexCategory))
    (𝟙 (⦋l⦌ : SimplexCategory)) = 𝟭 (G.cat m p q l) :=
  congrArg Cat.Hom.toFunctor (G.map_id _)

/-- Restrictions compose. -/
theorem restr_comp (γ : Canon.SegalGamma.mk m ⟶ Canon.SegalGamma.mk m')
    (γ' : Canon.SegalGamma.mk m' ⟶ Canon.SegalGamma.mk m'')
    (f : (⦋p'⦌ : SimplexCategory) ⟶ ⦋p⦌) (f' : (⦋p''⦌ : SimplexCategory) ⟶ ⦋p'⦌)
    (g : (⦋q'⦌ : SimplexCategory) ⟶ ⦋q⦌) (g' : (⦋q''⦌ : SimplexCategory) ⟶ ⦋q'⦌)
    (h : (⦋l'⦌ : SimplexCategory) ⟶ ⦋l⦌) (h' : (⦋l''⦌ : SimplexCategory) ⟶ ⦋l'⦌) :
    G.restr γ f g h ⋙ G.restr γ' f' g' h' = G.restr (γ ≫ γ') (f' ≫ f) (g' ≫ g) (h' ≫ h) :=
  (congrArg Cat.Hom.toFunctor (G.map_comp _ _)).symm

/-- Restriction along maps equal to identities fixes objects. -/
theorem restr_self_obj {f : (⦋p⦌ : SimplexCategory) ⟶ ⦋p⦌} (hf : f = 𝟙 _)
    {g : (⦋q⦌ : SimplexCategory) ⟶ ⦋q⦌} (hg : g = 𝟙 _)
    {h : (⦋l⦌ : SimplexCategory) ⟶ ⦋l⦌} (hh : h = 𝟙 _) (x : G.cat m p q l) :
    (G.restr (𝟙 _) f g h).obj x = x := by
  rw [restr_congr _ hf hg hh, restr_id]
  rfl

/-- Restrictions along equal maps agree on objects. -/
theorem restr_obj_congr (γ : Canon.SegalGamma.mk m ⟶ Canon.SegalGamma.mk m')
    {f f' : (⦋p'⦌ : SimplexCategory) ⟶ ⦋p⦌} (hf : f = f')
    {g g' : (⦋q'⦌ : SimplexCategory) ⟶ ⦋q⦌} (hg : g = g')
    {h h' : (⦋l'⦌ : SimplexCategory) ⟶ ⦋l⦌} (hh : h = h') (x : G.cat m p q l) :
    (G.restr γ f g h).obj x = (G.restr γ f' g' h').obj x :=
  Functor.congr_obj (restr_congr γ hf hg hh) x

/-- Two restrictions in a row are one. -/
theorem restr_restr_obj (γ : Canon.SegalGamma.mk m ⟶ Canon.SegalGamma.mk m')
    {f : (⦋p'⦌ : SimplexCategory) ⟶ ⦋p⦌} {f' : (⦋p''⦌ : SimplexCategory) ⟶ ⦋p'⦌}
    {g : (⦋q'⦌ : SimplexCategory) ⟶ ⦋q⦌} {g' : (⦋q''⦌ : SimplexCategory) ⟶ ⦋q'⦌}
    {h : (⦋l'⦌ : SimplexCategory) ⟶ ⦋l⦌} {h' : (⦋l''⦌ : SimplexCategory) ⟶ ⦋l'⦌}
    {f'' : (⦋p''⦌ : SimplexCategory) ⟶ ⦋p⦌} {g'' : (⦋q''⦌ : SimplexCategory) ⟶ ⦋q⦌}
    {h'' : (⦋l''⦌ : SimplexCategory) ⟶ ⦋l⦌} (hf : f' ≫ f = f'') (hg : g' ≫ g = g'')
    (hh : h' ≫ h = h'') (x : G.cat m p q l) :
    (G.restr (𝟙 _) f' g' h').obj ((G.restr γ f g h).obj x) = (G.restr γ f'' g'' h'').obj x := by
  refine (Functor.congr_obj (restr_comp γ (𝟙 _) f f' g g' h h') x).trans ?_
  rw [Category.comp_id, restr_congr γ hf hg hh]

/-- A morphism fixing the ends of strings of length one is an identity at every point of them. -/
theorem FixesS.exists_eqToHom {x y : G.cat m p q 1} {v : x ⟶ y} (hv : FixesS v)
    (θ : (⦋0⦌ : SimplexCategory) ⟶ ⦋1⦌) :
    ∃ e, (G.restrS m p q θ).map v = eqToHom e := by
  obtain ⟨a, rfl⟩ : ∃ a, θ = SimplexCategory.δ a :=
    ⟨Fin.rev (θ.toOrderHom 0), by
      ext i
      rw [Subsingleton.elim (α := Fin 1) i 0]
      generalize θ.toOrderHom 0 = a
      fin_cases a <;> rfl⟩
  exact hv a

/-- A chain of strings of grids is constant along the lengths of strings when all its morphisms
restrict to identities on each of the points of the strings. -/
theorem isConstantAlong_chainVertex {γ : Canon.SegalGamma} {k : Canon.MultiSimplex 4}
    (x : ComposableArrows (G.obj (γ, op (k 0), op (k 1), op (k 2))) (k 3).len)
    (h : ∀ (θ : (⦋0⦌ : SimplexCategory) ⟶ k 2) {i j : Fin ((k 3).len + 1)} (f : i ⟶ j),
      ∃ e, (G.map (X := (γ, op (k 0), op (k 1), op (k 2)))
        (Y := (γ, op (k 0), op (k 1), op ⦋0⦌)) (𝟙 γ, 𝟙 _, 𝟙 _, θ.op)).toFunctor.map (x.map f) =
          eqToHom e) :
    ∀ i ∈ ({2} : Set (Fin 4)), Canon.GammaSpace.IsConstantAlong (vertexDiagram G.stringSpace) i
      (γ := γ) (k := k) (chainVertex x) := by
  rintro i rfl k' φ hk'
  refine ⟨(vertexDiagram G.stringSpace).map (X := (γ, op k'))
    (Y := (γ, op (Canon.MultiSimplicialSpace.zeroAbove 2 k')))
    (𝟙 γ, (Canon.MultiSimplicialSpace.fromZeroAbove 2 k').op)
      ((vertexDiagram G.stringSpace).map (X := (γ, op k)) (Y := (γ, op k')) (𝟙 γ, φ.op)
        (chainVertex x)), ?_⟩
  rw [Canon.GammaSpace.map_map_index, toZeroAbove_fromZeroAbove]
  refine (Canon.GammaSpace.map_map_index φ _ _).trans ?_
  refine (coreNerve_map_chainVertex _ _ x).trans
    (Eq.trans (congrArg chainVertex ?_) (coreNerve_map_chainVertex _ _ x).symm)
  refine chainsFunctor_first (congrArg G.map ?_) (φ 3) x fun {i j} f ↦ ?_
  · exact Prod.ext rfl (Prod.ext (congrArg Quiver.Hom.op (Category.id_comp (φ 0)))
      (Prod.ext (congrArg Quiver.Hom.op (Category.id_comp (φ 1)))
        (congrArg Quiver.Hom.op (Category.id_comp (φ 2)))))
  obtain ⟨e, he⟩ := h (eqToHom hk'.symm ≫ φ 2) f
  have hF : G.map (X := (γ, op (k 0), op (k 1), op (k 2)))
      (Y := (γ, op (k' 0), op (k' 1), op (k' 2))) (𝟙 γ, (φ 0).op, (φ 1).op, (φ 2).op) =
      G.map (X := (γ, op (k 0), op (k 1), op (k 2))) (Y := (γ, op (k 0), op (k 1), op ⦋0⦌))
          (𝟙 γ, 𝟙 _, 𝟙 _, (eqToHom hk'.symm ≫ φ 2).op) ≫
        G.map (X := (γ, op (k 0), op (k 1), op ⦋0⦌)) (Y := (γ, op (k' 0), op (k' 1), op (k' 2)))
          (𝟙 γ, (φ 0).op, (φ 1).op, (eqToHom hk').op) := by
    rw [← G.map_comp]
    refine congrArg G.map (Prod.ext (Category.id_comp _).symm
      (Prod.ext (Category.id_comp _).symm (Prod.ext (Category.id_comp _).symm ?_)))
    exact congrArg Quiver.Hom.op ((show eqToHom hk' ≫ eqToHom hk'.symm ≫ φ 2 = φ 2 by
      rw [← Category.assoc, eqToHom_trans, eqToHom_refl, Category.id_comp]).symm)
  refine ⟨?_, ?_⟩
  · exact (Functor.congr_obj (congrArg Cat.Hom.toFunctor hF) _).trans
      ((congrArg _ e).trans (Functor.congr_obj (congrArg Cat.Hom.toFunctor hF) _).symm)
  refine (Functor.congr_hom (congrArg Cat.Hom.toFunctor hF) _).trans ?_
  refine (congrArg (fun z ↦ _ ≫ z ≫ _) ((congrArg
    (Cat.Hom.toFunctor (G.map (X := (γ, op (k 0), op (k 1), op ⦋0⦌))
      (Y := (γ, op (k' 0), op (k' 1), op (k' 2)))
        (𝟙 γ, (φ 0).op, (φ 1).op, (eqToHom hk').op))).map he).trans (eqToHom_map _ e))).trans ?_
  exact (congrArg (fun z ↦ _ ≫ z) (eqToHom_trans _ _)).trans (eqToHom_trans _ _)

/-- A chain of length zero is constant along the lengths of strings. -/
theorem isConstantAlong_length_zero {γ : Canon.SegalGamma} {k : Canon.MultiSimplex 4}
    (x : ComposableArrows (G.obj (γ, op (k 0), op (k 1), op (k 2))) (k 3).len)
    (hk : (k 3).len = 0) :
    ∀ i ∈ ({2} : Set (Fin 4)), Canon.GammaSpace.IsConstantAlong (vertexDiagram G.stringSpace) i
      (γ := γ) (k := k) (chainVertex x) :=
  isConstantAlong_chainVertex x fun θ {i j} f ↦ by
    obtain rfl : i = j := Fin.ext (by omega)
    refine ⟨rfl, ?_⟩
    rw [Subsingleton.elim f (𝟙 i), CategoryTheory.Functor.map_id]
    exact CategoryTheory.Functor.map_id _ _

end GridDiagram

end BraidedDualizability.BrTensModel

end
