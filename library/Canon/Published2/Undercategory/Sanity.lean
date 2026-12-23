/-
Tests for the undercategories of higher categories.
-/
import Canon.Lemmas.HigherCat.ClosedCellsDiscrete
import Canon.Published2.SegalSpace.UnderSlice.Sanity
import Canon.Published2.Undercategory

/-!
# Tests for undercategories

The first row of an undercategory is the under-slice of a Segal space, the cells of all bidegrees
are described for sets of cells, the squares also in a strict higher category, and the objects of
the undercategory of the unit are the arrows out of the unit. -/

namespace Published2.UndercategoryTest

universe u

open CategoryTheory Simplicial Opposite HigherCat MonoidalCategory CartesianMonoidalCategory
open Published2.Undercategory

noncomputable section

variable {n : ℕ} {U X : SimplicialObject (NUpleSimplicialSpace.{u} n)} (f : U ⟶ X)

/-- **The first row.**  In the lowest degree of the later directions the undercategory is the
homotopy fibre product of the first vertex of the cells and the objects of `U`. -/
theorem nonempty_iso_firstRow (a : SimplexCategoryᵒᵖ)
    {x : (U _⦋0⦌).obj (op (zeroIndex n)) ⟶ (X _⦋0⦌).obj (op (zeroIndex n))}
    (hx : (f.app (op ⦋0⦌)).app (op (zeroIndex n)) = x) :
    Nonempty ((((under n).obj (Arrow.mk f)).obj a).obj (op (zeroIndex n)) ≅
      hoPullback ((((Decalage.vertex _).app X).app a).app (op (zeroIndex n))) x) := by
  have h : toZero (zeroIndex n) = 𝟙 _ := hom_zeroIndex_ext _ _
  have hy : (U _⦋0⦌).map (toZero (zeroIndex n)).op ≫ (f.app (op ⦋0⦌)).app (op (zeroIndex n)) =
      x := by
    rw [h, op_id, CategoryTheory.Functor.map_id, Category.id_comp, hx]
  subst hy
  exact ⟨Iso.refl _⟩

/-- **The undercategory of one object** has in its first row the under-slice of the first row. -/
theorem nonempty_iso_under
    (f : (SimplicialObject.const _).obj (NUpleSimplicialSpace.const n Δ[0]) ⟶ X)
    (a : SimplexCategoryᵒᵖ) :
    Nonempty ((((under n).obj (Arrow.mk f)).obj a).obj (op (zeroIndex n)) ≅
      (SegalSpace.under (X ⋙ (evaluation _ _).obj (op (zeroIndex n)))
        (SSet.yonedaEquiv ((f.app (op ⦋0⦌)).app (op (zeroIndex n))))).obj a) :=
  nonempty_iso_firstRow f a (eq_const_yonedaEquiv _)

/-- **Sets of cells.**  If the levels of `X` are sets, a cell of bidegree `(a, k)` of the
undercategory is a cell of `X` of bidegree `(1 + a, k)` with an object of `U` whose image is its
first vertex. -/
theorem nonempty_equiv_cells (hX : ∀ a k, HasConstantPaths ((X.obj a).obj k))
    (a : SimplexCategoryᵒᵖ) (k : (Fin n → SimplexCategory)ᵒᵖ) :
    Nonempty (((((under n).obj (Arrow.mk f)).obj a).obj k) _⦋0⦌ ≃
      {c : ((((Decalage.dec _).obj X).obj a).obj k) _⦋0⦌ ×
          ((U _⦋0⦌).obj (op (zeroIndex n))) _⦋0⦌ //
        ((((Decalage.vertex _).app X).app a).app k).app (op ⦋0⦌) c.1 =
          ((X _⦋0⦌).map (toZero k.unop).op).app (op ⦋0⦌)
            (((f.app (op ⦋0⦌)).app (op (zeroIndex n))).app (op ⦋0⦌) c.2)}) := by
  have hp := hX (op ⦋0⦌) k
  have hf : (U _⦋0⦌).map (toZero k.unop).op ≫ (f.app (op ⦋0⦌)).app k =
      (f.app (op ⦋0⦌)).app (op (zeroIndex n)) ≫ (X _⦋0⦌).map (toZero k.unop).op :=
    (f.app (op ⦋0⦌)).naturality _
  have h : (((under n).obj (Arrow.mk f)).obj a).obj k =
      hoPullback ((((Decalage.vertex _).app X).app a).app k)
        ((U _⦋0⦌).map (toZero k.unop).op ≫ (f.app (op ⦋0⦌)).app k) := rfl
  rw [h, hf]
  refine ⟨Equiv.ofBijective (fun p ↦ ⟨((hoPullback.fst _ _).app (op ⦋0⦌) p,
    (hoPullback.snd _ _).app (op ⦋0⦌) p), ?_⟩) ⟨fun p q h ↦ ?_, fun c ↦ ?_⟩⟩
  · exact congrArg (fun φ ↦ φ.app (op ⦋0⦌) p) (hp.hoPullback_condition _ _)
  · have h' := congrArg Subtype.val h
    exact hoPullback.vertex_ext_of_hasConstantPaths hp (congrArg Prod.fst h') (congrArg Prod.snd h')
  · obtain ⟨p, h₁, h₂⟩ := hoPullback.exists_app_fst_eq_and_app_snd_eq
      ((((Decalage.vertex _).app X).app a).app k)
      ((f.app (op ⦋0⦌)).app (op (zeroIndex n)) ≫ (X _⦋0⦌).map (toZero k.unop).op) _ _ c.2
    exact ⟨p, Subtype.ext (Prod.ext h₁ h₂)⟩

/-! ### The arrows of the first direction -/

/-- A face of the cells of `X`, for sets of cells. -/
abbrev face (X : SimplicialObject (NUpleSimplicialSpace.{u} n)) (k : (Fin n → SimplexCategory)ᵒᵖ)
    {m : ℕ} (i : Fin (m + 2)) : ((X _⦋m + 1⦌).obj k) _⦋0⦌ → ((X _⦋m⦌).obj k) _⦋0⦌ :=
  ((X.δ i).app k).app (op ⦋0⦌)

/-- The degenerate cells of `X` in the later directions. -/
abbrev degenerate (X : SimplicialObject (NUpleSimplicialSpace.{u} n))
    (k : (Fin n → SimplexCategory)ᵒᵖ) (m : ℕ) :
    ((X _⦋m⦌).obj (op (zeroIndex n))) _⦋0⦌ → ((X _⦋m⦌).obj k) _⦋0⦌ :=
  ((X _⦋m⦌).map (toZero k.unop).op).app (op ⦋0⦌)

/-- The simplicial identity for two faces. -/
theorem face_face (k : (Fin n → SimplexCategory)ᵒᵖ) {m : ℕ} {i j : Fin (m + 2)} (h : i ≤ j)
    (c : ((X _⦋m + 1 + 1⦌).obj k) _⦋0⦌) :
    face X k i (face X k j.succ c) = face X k j (face X k i.castSucc c) :=
  congrArg (fun φ => (φ.app k).app (op ⦋0⦌) c) (X.δ_comp_δ h)

/-- **The undercategory is the lax one.** Suppose that the levels of `X` are sets and that its
triangles are the composable pairs, as in a strict higher category. Then a cell of bidegree `(1, k)`
of the undercategory is a `k`-cell `α : g ⇒ g'` between arrows of `X` that start at the image of an
object of `U`, with a `k`-cell `β : h ⇒ h'` between arrows that start where those end. Neither need
be degenerate. The other end of the square is the composite cell `h ∘ g ⇒ h' ∘ g'`. -/
theorem nonempty_equiv_squares (hX : ∀ a k, HasConstantPaths ((X.obj a).obj k))
    (k : (Fin n → SimplexCategory)ᵒᵖ)
    (hS : ∀ α β : ((X _⦋1⦌).obj k) _⦋0⦌, face X k 0 α = face X k 1 β →
      ∃! c, face X k 2 c = α ∧ face X k 0 c = β) :
    Nonempty (((((under n).obj (Arrow.mk f)) _⦋1⦌).obj k) _⦋0⦌ ≃
      {t : (((X _⦋1⦌).obj k) _⦋0⦌ × ((X _⦋1⦌).obj k) _⦋0⦌) ×
          ((U _⦋0⦌).obj (op (zeroIndex n))) _⦋0⦌ //
        face X k 1 t.1.1 =
            degenerate X k 0 (((f.app (op ⦋0⦌)).app (op (zeroIndex n))).app (op ⦋0⦌) t.2) ∧
          face X k 0 t.1.1 = face X k 1 t.1.2}) := by
  obtain ⟨e⟩ := nonempty_equiv_cells f hX (op ⦋1⦌) k
  have key : ∀ c : ((X _⦋2⦌).obj k) _⦋0⦌,
      ((((Decalage.vertex _).app X).app (op ⦋1⦌)).app k).app (op ⦋0⦌) c =
        face X k 1 (face X k 2 c) := by
    intro c
    refine Eq.trans ?_ (congrArg (fun φ => (φ.app k).app (op ⦋0⦌) c)
      (X.map_comp (SimplexCategory.δ (2 : Fin 3)).op (SimplexCategory.δ (1 : Fin 2)).op))
    refine congrArg (fun g : ⦋0⦌ ⟶ ⦋2⦌ => ((X.map g.op).app k).app (op ⦋0⦌) c) ?_
    ext i : 3
    fin_cases i
    rfl
  refine ⟨e.trans (Equiv.ofBijective
    (fun c => ⟨((face X k 2 c.1.1, face X k 0 c.1.1), c.1.2), ?_, ?_⟩)
    ⟨fun c c' h => ?_, fun t => ?_⟩)⟩
  · exact (key _).symm.trans c.2
  · exact face_face k (i := 0) (j := 1) (Fin.zero_le _) c.1.1
  · obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (congrArg Subtype.val h)
    obtain ⟨h1, h0⟩ := Prod.ext_iff.1 h1
    exact Subtype.ext (Prod.ext ((hS (face X k 2 c'.1.1) (face X k 0 c'.1.1)
      (face_face k (i := 0) (j := 1) (Fin.zero_le _) c'.1.1)).unique ⟨h1, h0⟩ ⟨rfl, rfl⟩) h2)
  · obtain ⟨⟨⟨α, β⟩, u⟩, h1, h0⟩ := t
    obtain ⟨c, ⟨hc2, hc0⟩, -⟩ := hS α β h0
    exact ⟨⟨(c, u), (key c).trans ((congrArg (face X k 1) hc2).trans h1)⟩,
      Subtype.ext (Prod.ext (Prod.ext hc2 hc0) rfl)⟩

/-- The undercategory of the unit has at `⟨m⟩` that of the unit objects of `A⟨m⟩`. -/
theorem unitUnder_obj (A : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1)) (m : SegalGamma) :
    ((unitUnder n).obj A).obj m = (joinFirst n).obj ((under n).obj
      (Arrow.mk ((splitFirst n).map (A.map (SegalGamma.unitHom m))))) :=
  rfl

/-- **The objects are the arrows out of the unit**: the arrows of `A⟨m⟩` with a path from their
source to the image of an object of `A⟨0⟩`. -/
theorem nonempty_iso_unitUnder (A : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1))
    (m : SegalGamma) :
    Nonempty ((((unitUnder n).obj A).obj m).obj (op (zeroIndex (n + 1))) ≅
      hoPullback ((((splitFirst n).obj (A.obj m)).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op).app
        (op (zeroIndex n))) ((A.map (SegalGamma.unitHom m)).app
          (op ((consFunctor n).obj (⦋0⦌, zeroIndex n))))) :=
  nonempty_iso_firstRow ((splitFirst n).map (A.map (SegalGamma.unitHom m))) (op ⦋0⦌) rfl

end

end Published2.UndercategoryTest
