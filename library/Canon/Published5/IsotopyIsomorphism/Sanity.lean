import Canon.Lemmas.Published5.IsotopyIsomorphism
import Canon.Lemmas.Published5.VectorSpaceTheory
import Canon.Published5.IsotopyIsomorphism

/-!
# Tests for the isomorphisms induced by isotopies
-/

namespace Published5

namespace IsotopyIsomorphismSanity

universe w

open CategoryTheory Simplicial Opposite
open FactorizationHomology FactorizationHomology.MarkedPointSurface FactorizationHomology.Bridge
open InfinityCat.OperadicNerve PrTensor CellMap

variable {k : Type w} [CommRing k] {𝔾 : (Mkd2Op.{w + 1}).1 ⟶ PrOp.{w} k}
  {A B B' B'' C : Families.{w + 1}} {F : A ⟶ B} {G : B ⟶ C} {F' : A ⟶ B'} {G' : B' ⟶ C}
  {F'' : A ⟶ B''} {G'' : B'' ⟶ C} {X Y Y' Y'' Z : PrOp.Fam.{w} k} {f : X ⟶ Y} {g : Y ⟶ Z}
  {f' : X ⟶ Y'} {g' : Y' ⟶ Z} {f'' : X ⟶ Y''} {g'' : Y'' ⟶ Z}

/-- Value. The morphisms between which an induced isomorphism goes are composites of the values at
the four embeddings, which cover the marked points. -/
theorem edges {γ : Path (F ≫ G) (F' ≫ G')} {α : f ≫ g ⟶ f' ≫ g'}
    (h : IsInducedByIsotopy 𝔾 γ f g f' g' α) :
    ∃ (hF : CoversMarks F) (hG : CoversMarks G) (hF' : CoversMarks F') (hG' : CoversMarks G'),
      𝔾.app _ ⟨edge F, Mkd2Op.edge_mem F hF⟩ = PrOp.edge f ∧
      𝔾.app _ ⟨edge G, Mkd2Op.edge_mem G hG⟩ = PrOp.edge g ∧
      𝔾.app _ ⟨edge F', Mkd2Op.edge_mem F' hF'⟩ = PrOp.edge f' ∧
      𝔾.app _ ⟨edge G', Mkd2Op.edge_mem G' hG'⟩ = PrOp.edge g' := by
  obtain ⟨s, s', e, a, hs, hs', h, h'⟩ := h
  obtain ⟨hF, hG, hf, hg⟩ := exists_edge_eq hs h
  obtain ⟨hF', hG', hf', hg'⟩ := exists_edge_eq hs' h'
  exact ⟨hF, hG, hF', hG', hf, hg, hf', hg'⟩

/-- Property. An isotopy between composites of embeddings that cover the marked points induces
exactly one isomorphism between the composites of their values. -/
theorem existsUnique (hF : CoversMarks F) (hG : CoversMarks G) (hF' : CoversMarks F')
    (hG' : CoversMarks G') (hf : 𝔾.app _ ⟨edge F, Mkd2Op.edge_mem F hF⟩ = PrOp.edge f)
    (hg : 𝔾.app _ ⟨edge G, Mkd2Op.edge_mem G hG⟩ = PrOp.edge g)
    (hf' : 𝔾.app _ ⟨edge F', Mkd2Op.edge_mem F' hF'⟩ = PrOp.edge f')
    (hg' : 𝔾.app _ ⟨edge G', Mkd2Op.edge_mem G' hG'⟩ = PrOp.edge g')
    (γ : Path (F ≫ G) (F' ≫ G')) : ∃! α, IsInducedByIsotopy 𝔾 γ f g f' g' α :=
  existsUnique_isInducedByIsotopy hF hG hF' hG' hf hg hf' hg' γ

/-- Example. For every map on marked surfaces an isotopy between composites of embeddings that cover
the marked points induces an isomorphism between composites of values. -/
theorem exists_isInducedByIsotopy (𝔾 : (Mkd2Op.{w + 1}).1 ⟶ PrOp.{w} k) (hF : CoversMarks F)
    (hG : CoversMarks G) (hF' : CoversMarks F') (hG' : CoversMarks G')
    (γ : Path (F ≫ G) (F' ≫ G')) :
    ∃ (X Y Y' Z : PrOp.Fam.{w} k) (f : X ⟶ Y) (g : Y ⟶ Z) (f' : X ⟶ Y') (g' : Y' ⟶ Z)
      (α : f ≫ g ⟶ f' ≫ g'), IsInducedByIsotopy 𝔾 γ f g f' g' α := by
  obtain ⟨D, rfl⟩ : ∃ D : CellMap k (Mkd2Op.{w + 1}).1, D.toHom = 𝔾 := ⟨ofHom 𝔾, toHom_ofHom 𝔾⟩
  exact ⟨_, _, _, _, embeddingValue D hF, embeddingValue D hG, embeddingValue D hF',
    embeddingValue D hG', inv (compositeValue D hF hG) ≫ _,
    (isInducedByIsotopy_iff D hF hG hF' hG' γ _).2 (IsIso.hom_inv_id_assoc _ _)⟩

/-- Property. The constant isotopy induces the identity. -/
theorem refl {α : f ≫ g ⟶ f ≫ g} (h : IsInducedByIsotopy 𝔾 (Path.refl (F ≫ G)) f g f g α) :
    α = 𝟙 _ := by
  obtain ⟨hF, hG, hf, hg⟩ : ∃ (hF : CoversMarks F) (hG : CoversMarks G),
      𝔾.app _ ⟨edge F, Mkd2Op.edge_mem F hF⟩ = PrOp.edge f ∧
        𝔾.app _ ⟨edge G, Mkd2Op.edge_mem G hG⟩ = PrOp.edge g := by
    obtain ⟨s, s', e, a, hs, -, h, -⟩ := h
    exact exists_edge_eq hs h
  obtain ⟨D, rfl⟩ : ∃ D : CellMap k (Mkd2Op.{w + 1}).1, D.toHom = 𝔾 := ⟨ofHom 𝔾, toHom_ofHom 𝔾⟩
  obtain ⟨rfl, rfl, h₁⟩ := Arr.mk.inj (arr_embeddingValue hF hf)
  obtain ⟨-, rfl, h₂⟩ := Arr.mk.inj (arr_embeddingValue hG hg)
  obtain rfl := eq_of_heq h₁
  obtain rfl := eq_of_heq h₂
  have := (isInducedByIsotopy_iff D hF hG hF hG _ α).1 h
  rw [isotopyValue_refl, Category.id_comp] at this
  exact (cancel_epi_id _).1 this

/-- Property. One isotopy after another induces one isomorphism after the other. -/
theorem trans {γ : Path (F ≫ G) (F' ≫ G')} {γ' : Path (F' ≫ G') (F'' ≫ G'')}
    {α : f ≫ g ⟶ f' ≫ g'} {α' : f' ≫ g' ⟶ f'' ≫ g''} (h : IsInducedByIsotopy 𝔾 γ f g f' g' α)
    (h' : IsInducedByIsotopy 𝔾 γ' f' g' f'' g'' α') :
    IsInducedByIsotopy 𝔾 (γ.trans γ') f g f'' g'' (α ≫ α') := by
  obtain ⟨hF, hG, hF', hG', hf, hg, hf', hg'⟩ := edges h
  obtain ⟨-, -, hF'', hG'', -, -, hf'', hg''⟩ := edges h'
  obtain ⟨D, rfl⟩ : ∃ D : CellMap k (Mkd2Op.{w + 1}).1, D.toHom = 𝔾 := ⟨ofHom 𝔾, toHom_ofHom 𝔾⟩
  obtain ⟨rfl, rfl, h₁⟩ := Arr.mk.inj (arr_embeddingValue hF hf)
  obtain ⟨-, rfl, h₂⟩ := Arr.mk.inj (arr_embeddingValue hG hg)
  obtain ⟨-, rfl, h₃⟩ := Arr.mk.inj (arr_embeddingValue hF' hf')
  obtain ⟨-, -, h₄⟩ := Arr.mk.inj (arr_embeddingValue hG' hg')
  obtain ⟨-, rfl, h₅⟩ := Arr.mk.inj (arr_embeddingValue hF'' hf'')
  obtain ⟨-, -, h₆⟩ := Arr.mk.inj (arr_embeddingValue hG'' hg'')
  obtain rfl := eq_of_heq h₁
  obtain rfl := eq_of_heq h₂
  obtain rfl := eq_of_heq h₃
  obtain rfl := eq_of_heq h₄
  obtain rfl := eq_of_heq h₅
  obtain rfl := eq_of_heq h₆
  rw [isInducedByIsotopy_iff] at h h' ⊢
  rw [isotopyValue_trans D _ (coversMarks_comp hF' hG'), ← Category.assoc, h, Category.assoc, h',
    Category.assoc]

/-- Property. Homotopic isotopies induce the same isomorphism. -/
theorem congr {γ γ' : Path (F ≫ G) (F' ≫ G')} (hγ : γ.Homotopic γ') {α : f ≫ g ⟶ f' ≫ g'}
    (h : IsInducedByIsotopy 𝔾 γ f g f' g' α) : IsInducedByIsotopy 𝔾 γ' f g f' g' α := by
  obtain ⟨hF, hG, hF', hG', hf, hg, hf', hg'⟩ := edges h
  obtain ⟨D, rfl⟩ : ∃ D : CellMap k (Mkd2Op.{w + 1}).1, D.toHom = 𝔾 := ⟨ofHom 𝔾, toHom_ofHom 𝔾⟩
  obtain ⟨rfl, rfl, h₁⟩ := Arr.mk.inj (arr_embeddingValue hF hf)
  obtain ⟨-, rfl, h₂⟩ := Arr.mk.inj (arr_embeddingValue hG hg)
  obtain ⟨-, rfl, h₃⟩ := Arr.mk.inj (arr_embeddingValue hF' hf')
  obtain ⟨-, -, h₄⟩ := Arr.mk.inj (arr_embeddingValue hG' hg')
  obtain rfl := eq_of_heq h₁
  obtain rfl := eq_of_heq h₂
  obtain rfl := eq_of_heq h₃
  obtain rfl := eq_of_heq h₄
  rw [isInducedByIsotopy_iff] at h ⊢
  rwa [← isotopyValue_congr D _ _ hγ]

/-- Property. If only the second of two embeddings moves, the isomorphism is the one that its
isotopy induces, beside the value at the first embedding. -/
theorem precomp {H : B ⟶ C} {β : Path G H} {h : Y ⟶ Z} {b : g ⟶ h} (hF : CoversMarks F)
    (hf : 𝔾.app _ ⟨edge F, Mkd2Op.edge_mem F hF⟩ = PrOp.edge f)
    (hb : IsInducedByIsotopy 𝔾 (pathPrecomp Fam.continuous_comp_hom (𝟙 B) β rfl rfl)
      (𝟙 Y) g (𝟙 Y) h b) :
    IsInducedByIsotopy 𝔾 (pathPrecomp Fam.continuous_comp_hom F β rfl rfl) f g f h
      (PrOp.Fam.whiskerLeft f b) := by
  obtain ⟨hI, hG, -, hH, -, hg, -, hh⟩ := edges hb
  obtain ⟨D, rfl⟩ : ∃ D : CellMap k (Mkd2Op.{w + 1}).1, D.toHom = 𝔾 := ⟨ofHom 𝔾, toHom_ofHom 𝔾⟩
  obtain ⟨rfl, rfl, h₁⟩ := Arr.mk.inj (arr_embeddingValue hF hf)
  obtain ⟨-, rfl, h₂⟩ := Arr.mk.inj (arr_embeddingValue hG hg)
  obtain ⟨-, -, h₃⟩ := Arr.mk.inj (arr_embeddingValue hH hh)
  obtain rfl := eq_of_heq h₁
  obtain rfl := eq_of_heq h₂
  obtain rfl := eq_of_heq h₃
  have key (u) (hu : embeddingValue D hI = u)
      (b : u ≫ embeddingValue D hG ⟶ u ≫ embeddingValue D hH)
      (hb : IsInducedByIsotopy D.toHom
        (pathPrecomp Fam.continuous_comp_hom (𝟙 B) β rfl rfl) u _ u _ b) :
      b = PrOp.Fam.whiskerLeft u (isotopyValue D hG hH β) := by
    subst hu
    exact (cancel_epi _).1 (((isInducedByIsotopy_iff D hI hG hI hH _ b).1 hb).trans
      (isotopyValue_precomp D hI hG hH β))
  have hb := (key _ (embeddingValue_id D B) b hb).trans
    (PrOp.Fam.cell_ext fun _ => PrOp.Fam.cellApp_whiskerLeft _ _ _)
  exact (isInducedByIsotopy_iff D hF hG hF hH _ _).2
    ((isotopyValue_precomp D hF hG hH β).trans (by rw [hb])).symm

/-- Property. The embedding of the empty family gives the distinguished object of a surface without
marked points, and embeddings send distinguished objects to distinguished objects.  The isomorphism
that an isotopy of embeddings induces intertwines these isomorphisms. -/
theorem distinguished {H : B ⟶ C} {β : Path G H} {h : Y ⟶ Z} {b : g ⟶ h} {F₀ : A ⟶ C} {f₀ : X ⟶ Z}
    {ρ : Path (F ≫ G) (F₀ ≫ 𝟙 C)} {σ : Path (F ≫ H) (F₀ ≫ 𝟙 C)} {p : f ≫ g ⟶ f₀ ≫ 𝟙 Z}
    {q : f ≫ h ⟶ f₀ ≫ 𝟙 Z} (hA : A.1 = 0)
    (hb : IsInducedByIsotopy 𝔾 (pathPrecomp Fam.continuous_comp_hom (𝟙 B) β rfl rfl)
      (𝟙 Y) g (𝟙 Y) h b)
    (hp : IsInducedByIsotopy 𝔾 ρ f g f₀ (𝟙 Z) p) (hq : IsInducedByIsotopy 𝔾 σ f h f₀ (𝟙 Z) q) :
    PrOp.Fam.whiskerLeft f b ≫ q = p := by
  obtain ⟨hF, hG, hF₀, hI, hf, hg, hf₀, hi⟩ := edges hp
  have hA' (K L : A ⟶ C) : K = L := Subtype.ext (funext fun i => (Fin.cast hA i).elim0)
  have ht := trans (precomp hF hf hb) hq
  rw [show (pathPrecomp Fam.continuous_comp_hom F β rfl rfl).trans σ = ρ from
    Path.ext (funext fun t => hA' _ _)] at ht
  exact (existsUnique hF hG hF₀ hI hf hg hf₀ hi ρ).unique ht hp

section VectorSpaces

open VectorSpaces

variable {K : Type w} [Field K] {a : Fin A.1 → Option (Fin B.1)} {b : Fin B.1 → Option (Fin C.1)}
  {a' : Fin A.1 → Option (Fin B'.1)} {b' : Fin B'.1 → Option (Fin C.1)}

/-- Example. Let every surface have the category of vector spaces as its value, and let embedded
surfaces act by the tensor product.  Then the isomorphism that an isotopy induces is the one that
sends pure tensors to pure tensors. -/
theorem vectorSpaces (hF : CoversMarks F) (hG : CoversMarks G) (hF' : CoversMarks F')
    (hG' : CoversMarks G') (ha : Fam.Hom.index F = a) (hb : Fam.Hom.index G = b)
    (ha' : Fam.Hom.index F' = a') (hb' : Fam.Hom.index G' = b') (γ : Path (F ≫ G) (F' ≫ G'))
    (α : (tensorHom K a).hom ≫ (tensorHom K b).hom ⟶ (tensorHom K a').hom ≫ (tensorHom K b').hom) :
    IsInducedByIsotopy (tensorTheory K) γ _ _ _ _ α ↔
      ∀ (V : Fin A.1 → ModuleCat.{w} K) (x : ∀ i, V i) (p : Fin C.1),
        (PrOp.Fam.cellApp α V p : (_ : ModuleCat K) ⟶ _)
            ((tensorHom K b).tuple _ ((tensorHom K a).tuple V x) p) =
          (tensorHom K b').tuple _ ((tensorHom K a').tuple V x) p := by
  have h i : (a i).bind b = Fam.Hom.index (F ≫ G) i := by
    rw [← ha, ← hb, Fam.Hom.index_comp]
  have h' i : (a' i).bind b' = Fam.Hom.index (F ≫ G) i := by
    rw [← ha', ← hb', index_eq_of_path γ, Fam.Hom.index_comp]
  rw [← tensorCell_comp_eq_iff h h']
  constructor
  · rintro ⟨s, s', e, c, hs, hs', t, t'⟩
    have t := (tensorTheory_app hs ha hb h).symm.trans t
    have t' := (tensorTheory_app hs' ha' hb' h').symm.trans t'
    obtain rfl : _ = e := PrOp.edge_injective ((PrOp.δ_one_triangle _ _ _).symm.trans
      ((congrArg _ t).trans (PrOp.δ_one_triangle _ _ c)))
    rw [PrOp.triangle_injective _ _ t]
    exact (PrOp.triangle_injective _ _ t').symm
  · intro e
    exact ⟨⟨_, Mkd2Op.triangle_mem (Path.refl _) hF hG (coversMarks_comp hF hG)⟩,
      ⟨_, Mkd2Op.triangle_mem γ hF' hG' (coversMarks_comp hF hG)⟩, _, tensorCell h, rfl, rfl,
      tensorTheory_app rfl ha hb h, (tensorTheory_app rfl ha' hb' h').trans (congrArg _ e.symm)⟩

end VectorSpaces

end IsotopyIsomorphismSanity

end Published5
