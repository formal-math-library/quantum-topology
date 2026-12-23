/-
The local system of determinant lines on the moduli spaces of surfaces.
-/
import Canon.Lemmas.StatementNotions.OpenModuli.OpenClosed.OutgoingPart
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.CategoryTheory.GradedObject
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# The local system of determinant lines

The moduli space of surfaces is given by its singular simplices, the families of surfaces.  A local
system on it assigns to each family the sections over it, which can be pulled back.

## Main definitions

* `StatementNotions.OpenModuli.ModuliSimplex`: the category of the singular simplices.
* `StatementNotions.OpenModuli.detSystem`: the local system of determinant lines.
-/

open AlgebraicTopology CategoryTheory ChainFactorization Function Module Opposite Set

universe u v

noncomputable section

namespace StatementNotions.OpenModuli

section Pullback

variable {S T Z : Type u} [TopologicalSpace S] [TopologicalSpace T] [TopologicalSpace Z]
  {A : Set S} {B : Set T} {C : Set Z}

theorem map_comp_symm_symm {i : ℕ} {f : C(S, T)} {g : C(T, Z)} {hf : MapsTo f A B}
    {hg : MapsTo g B C} (hk : MapsTo (g.comp f) A C)
    (hf' : Bijective (relativeCohomology.map ℤ ℤ i f hf))
    (hg' : Bijective (relativeCohomology.map ℤ ℤ i g hg)) (c : relativeCohomology ℤ S ℤ A i) :
    relativeCohomology.map ℤ ℤ i (g.comp f) hk ((LinearEquiv.ofBijective _ hg').symm
      ((LinearEquiv.ofBijective _ hf').symm c)) = c :=
  (relativeCohomology.map_map ℤ ℤ i g f hg hf _ hk).symm.trans
    ((congrArg _ ((LinearEquiv.ofBijective _ hg').apply_symm_apply _)).trans
      ((LinearEquiv.ofBijective _ hf').apply_symm_apply c))

namespace surfaceLine

variable {K : Type v} [CommRing K] {d : ℤ}

theorem pull_of_eq_id {f : C(S, S)} {h : MapsTo f A A} {hf : IsLineIso f h} (e : f = .id S)
    (s : surfaceLine K d A) : pull f h hf s = s := by
  subst e
  exact linePower.map_of_eq_id
    (fun v => (LinearEquiv.symm_apply_eq _).2 (Prod.ext
      (LinearMap.congr_fun (relativeCohomology.map_id ℤ ℤ ∅ 0 _) v.1).symm
      (LinearMap.congr_fun (relativeCohomology.map_id ℤ ℤ ∅ 0 _) v.2).symm))
    (fun w => (LinearEquiv.symm_apply_eq _).2
      (LinearMap.congr_fun (relativeCohomology.map_id ℤ ℤ ∅ 1 _) w).symm) s

theorem pull_of_eq_comp {f : C(S, T)} {g : C(T, Z)} {k : C(S, Z)} {hf : MapsTo f A B}
    {hg : MapsTo g B C} {hk : MapsTo k A C} {hf' : IsLineIso f hf} {hg' : IsLineIso g hg}
    {hk' : IsLineIso k hk} (e : k = g.comp f) (s : surfaceLine K d C) :
    pull k hk hk' s = pull f hf hf' (pull g hg hg' s) := by
  subst e
  exact linePower.map_of_eq_comp
    (fun v => (LinearEquiv.symm_apply_eq _).2 (Prod.ext
      (map_comp_symm_symm _ (hf'.1 0 two_pos) (hg'.1 0 two_pos) v.1).symm
      (map_comp_symm_symm _ hf'.2 hg'.2 v.2).symm))
    (fun w => (LinearEquiv.symm_apply_eq _).2
      (map_comp_symm_symm _ (hf'.1 1 one_lt_two) (hg'.1 1 one_lt_two) w).symm) s

end surfaceLine

end Pullback

variable {L : Type u} {α β : OpenClosedBoundary L}

/-- The singular simplices of the moduli space of surfaces from `α` to `β`: the families of surfaces
over extended simplices of any dimension. -/
def ModuliSimplex (α β : OpenClosedBoundary L) := Σ n : ℕ, OpenClosedFamily α β n

/-- A family of surfaces as a simplex. -/
abbrev OpenClosedFamily.simplex {n : ℕ} (X : OpenClosedFamily α β n) : ModuliSimplex α β := ⟨n, X⟩

/-- The degree of the determinant lines over a family of surfaces: the Euler characteristic of the
surfaces less the number of outgoing open boundaries. -/
def OpenClosedFamily.degree {n : ℕ} (X : OpenClosedFamily α β n) : ℤ :=
  finrank ℤ (relativeCohomology ℤ (ExtendedSimplex n × X.carrier) ℤ ∅ 0) -
    finrank ℤ (relativeCohomology ℤ (ExtendedSimplex n × X.carrier) ℤ ∅ 1) - β.numOpen

namespace ModuliSimplex

/-- A map from the simplex `X` to `Y`: a map of the vertices with an isomorphism of `X` with the
pullback of `Y`. -/
instance : Category (ModuliSimplex α β) where
  Hom X Y := {f : (Fin (X.1 + 1) → Fin (Y.1 + 1)) ×
    (ExtendedSimplex X.1 → X.2.carrier → Y.2.carrier) // X.2.IsIso (Y.2.comap f.1) f.2}
  id X := ⟨(id, fun _ x => x), OpenClosedFamily.isIso_of_eq X.2.comap_id.symm⟩
  comp {_ _ Z} f g := ⟨(g.1.1 ∘ f.1.1, fun b => g.1.2 (ExtendedSimplex.map f.1.1 b) ∘ f.1.2 b),
    (f.2.trans (g.2.comap f.1.1)).trans
      (OpenClosedFamily.isIso_of_eq (Z.2.comap_comp g.1.1 f.1.1).symm)⟩
  id_comp f := Subtype.ext (Prod.ext rfl (funext fun b => by dsimp only; rw [simplexMap_id]; rfl))
  assoc f g h := Subtype.ext (Prod.ext rfl (funext fun b => by
    dsimp only
    rw [simplexMap_comp]
    rfl))

/-- The map from the pullback of a simplex along a map of vertices. -/
def proj {m n : ℕ} (θ : Fin (m + 1) → Fin (n + 1)) (X : OpenClosedFamily α β n) :
    (X.comap θ).simplex ⟶ X.simplex := ⟨(θ, fun _ x => x), OpenClosedFamily.isIso_of_eq rfl⟩

variable {X Y Z : ModuliSimplex α β}

/-- The map of total spaces. -/
def total (f : X ⟶ Y) : C(ExtendedSimplex X.1 × X.2.carrier, ExtendedSimplex Y.1 × Y.2.carrier) :=
  (Y.2.comapMap f.1.1).comp (totalMap f.2.isEmbeddingFamily)

theorem mapsTo_total (f : X ⟶ Y) : MapsTo (total f) X.2.outgoingPart Y.2.outgoingPart :=
  (Y.2.mapsTo_comapMap f.1.1).comp fun q => (f.2.mem_outgoingPart_iff q).1

theorem isLineIso_total (f : X ⟶ Y) : IsLineIso (total f) (mapsTo_total f) :=
  ⟨bijective_map_of_isQuis ((Y.2.isQuis_comapMap_empty f.1.1 (mapsTo_empty _ _)).comp
    (f.2.isQuis_empty (mapsTo_empty _ _))),
    OpenClosedFamily.bijective_map_outgoingPart (total f) (mapsTo_total f) (fun k u =>
      ⟨(ExtendedSimplex.map f.1.1 u.1, u.2), Prod.ext rfl (f.2.outgoing (.inr k) u.1 u.2).symm⟩) _⟩

theorem total_id : total (𝟙 X) = .id _ :=
  ContinuousMap.ext fun q => Prod.ext (simplexMap_id q.1) rfl

theorem total_comp (f : X ⟶ Y) (g : Y ⟶ Z) : total (f ≫ g) = (total g).comp (total f) :=
  ContinuousMap.ext fun q => Prod.ext (simplexMap_comp g.1.1 f.1.1 q.1) rfl

theorem degree_eq (f : X ⟶ Y) : X.2.degree = Y.2.degree := by
  have h := (isLineIso_total f).1
  rw [OpenClosedFamily.degree, OpenClosedFamily.degree,
    (LinearEquiv.ofBijective _ (h 0 two_pos)).finrank_eq,
    (LinearEquiv.ofBijective _ (h 1 one_lt_two)).finrank_eq]

end ModuliSimplex

variable (K : Type u) [CommRing K] (d : ℤ)

/-- The sections of degree `e` of the `d`-th power of the determinant lines over a family. -/
def OpenClosedFamily.detSections {n : ℕ} (X : OpenClosedFamily α β n) (e : ℤ) :
    Submodule K (surfaceLine K d X.outgoingPart) where
  carrier := {s | e ≠ d * X.degree → s = 0}
  add_mem' hs ht h := (congrArg₂ (· + ·) (hs h) (ht h)).trans (add_zero _)
  zero_mem' _ := rfl
  smul_mem' r _ hs h := (congrArg (r • ·) (hs h)).trans (smul_zero _)

/-- The graded local system `det^d` of lines over `K` on the moduli space of surfaces from `α` to
`β`.

See more: costello-tcft-calabi-yau p.19
See more: costello-tcft-calabi-yau p.20
Convention: a local system is given by its sections over the singular simplices of the moduli space, the families of surfaces; `K^{O-}` is the zeroth cohomology of the outgoing open ends. The lines are made from bases of the integral cohomology, where determinants are signs. -/
def detSystem (α β : OpenClosedBoundary L) :
    (ModuliSimplex α β)ᵒᵖ ⥤ GradedObject ℤ (ModuleCat.{u} K) where
  obj X e := .of K (X.unop.2.detSections K d e)
  map f _ := ModuleCat.ofHom ((surfaceLine.pull _ _ (ModuliSimplex.isLineIso_total f.unop)).restrict
    fun _ hs h => (congrArg _ (hs (ModuliSimplex.degree_eq f.unop ▸ h))).trans (map_zero _))
  map_id X := funext fun _ => ModuleCat.hom_ext <| LinearMap.ext fun s => Subtype.ext <|
    surfaceLine.pull_of_eq_id (hf := ModuliSimplex.isLineIso_total (𝟙 X.unop))
      ModuliSimplex.total_id s.1
  map_comp f g := funext fun _ => ModuleCat.hom_ext <| LinearMap.ext fun s => Subtype.ext <|
    surfaceLine.pull_of_eq_comp (hf' := ModuliSimplex.isLineIso_total g.unop)
      (hg' := ModuliSimplex.isLineIso_total f.unop)
      (hk' := ModuliSimplex.isLineIso_total (g.unop ≫ f.unop))
      (ModuliSimplex.total_comp g.unop f.unop) s.1

end StatementNotions.OpenModuli
