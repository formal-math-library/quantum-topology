/-
2-simplices of the simplicial set of locally presentable linear categories, from natural
isomorphisms.
-/
import Canon.PrTensor.OperadCells
import Canon.Lemmas.InfinityCat.CoherentTriangle
import Canon.Lemmas.PrOperad.Cells

/-!
# 2-simplices of the ∞-operad of locally presentable linear categories

A 2-simplex of `PrTensor.PrOp k` with vertices the families `X`, `Y`, `Z` consists of
morphisms of families `f : X ⟶ Y`, `g : Y ⟶ Z`, `h : X ⟶ Z` and an isomorphism from `h` to the
composite `f ≫ g`.

* `PrOp.triangle f g a`: the 2-simplex of `f`, `g` and `a : h ⟶ f ≫ g`.
* `PrOp.δ_two_triangle`, `PrOp.δ_zero_triangle`, `PrOp.δ_one_triangle`: its faces are the edges
  of `f`, `g` and `h`.
* `PrOp.triangle_injective`: the 2-simplex determines the isomorphism.
* `PrOp.homotopy p`: the 2-simplex of an isomorphism `p : e ⟶ h`, with second edge an identity.
* `PrOp.IsCompositeCell S T f g c`: the 2-simplices `S` and `T` present the isomorphism `c`
  from a morphism of families to the composite `f ≫ g`.
* `PrOp.IsComparisonCell S S' T f g f' g' c`: the 2-simplices `S`, `S'` and `T` present the
  isomorphism `c` from the composite `f ≫ g` to the composite `f' ≫ g'`.
-/

universe w

open CategoryTheory Simplicial Opposite

namespace PrTensor

variable {k : Type w} [CommRing k]

namespace PrOp

open PrOp.Fam

/-- The end of the edge of an isomorphism `a : f ⟶ g` of morphisms of families is `g`. -/
theorem δ_zero_homEdge {X Y : PrOp.Fam.{w} k} {f g : X ⟶ Y} (a : f ⟶ g) :
    (SimplicialCategory.sHom X Y).δ 0 (homEdge a) = SimplicialCategory.homEquiv' X Y g := by
  rw [homEquiv'_eq]
  exact ComposableArrows.ext₀ rfl

/-- The origin of the edge of an isomorphism `a : f ⟶ g` of morphisms of families is `f`. -/
theorem δ_one_homEdge {X Y : PrOp.Fam.{w} k} {f g : X ⟶ Y} (a : f ⟶ g) :
    (SimplicialCategory.sHom X Y).δ 1 (homEdge a) = SimplicialCategory.homEquiv' X Y f := by
  rw [homEquiv'_eq]
  exact ComposableArrows.ext₀ rfl

/-- The 2-simplex of `PrOp k` given by two composable morphisms of families `f` and `g`, a
third morphism `h` with the origin of `f` and the end of `g`, and an isomorphism `a` from `h`
to the composite `f ≫ g`: its edge from the vertex `0` to the vertex `1` is `f`, its edge from
`1` to `2` is `g`, its edge from `0` to `2` is `h`, and `a` is its homotopy. -/
noncomputable def triangle {X Y Z : PrOp.Fam.{w} k} (f : X ⟶ Y) (g : Y ⟶ Z) {h : X ⟶ Z}
    (a : h ⟶ f ≫ g) : (PrOp.{w} k) _⦋2⦌ :=
  CoherentNerve.triangle f g (homEdge a) (δ_zero_homEdge a)

theorem δ_two_triangle {X Y Z : PrOp.Fam.{w} k} (f : X ⟶ Y) (g : Y ⟶ Z) {h : X ⟶ Z}
    (a : h ⟶ f ≫ g) : (PrOp.{w} k).δ 2 (triangle f g a) = edge f :=
  CoherentNerve.δ_two_triangle f g (homEdge a) (δ_zero_homEdge a)

theorem δ_zero_triangle {X Y Z : PrOp.Fam.{w} k} (f : X ⟶ Y) (g : Y ⟶ Z) {h : X ⟶ Z}
    (a : h ⟶ f ≫ g) : (PrOp.{w} k).δ 0 (triangle f g a) = edge g :=
  CoherentNerve.δ_zero_triangle f g (homEdge a) (δ_zero_homEdge a)

theorem δ_one_triangle {X Y Z : PrOp.Fam.{w} k} (f : X ⟶ Y) (g : Y ⟶ Z) {h : X ⟶ Z}
    (a : h ⟶ f ≫ g) : (PrOp.{w} k).δ 1 (triangle f g a) = edge h := by
  refine (CoherentNerve.δ_one_triangle f g (homEdge a) (δ_zero_homEdge a)).trans ?_
  rw [δ_one_homEdge, Equiv.symm_apply_apply]
  rfl

/-- Two isomorphisms of morphisms of families with the same edge are equal. -/
theorem homEdge_injective {X Y : PrOp.Fam.{w} k} {f g : X ⟶ Y} :
    Function.Injective (homEdge : (f ⟶ g) → (SimplicialCategory.sHom X Y) _⦋1⦌) := by
  intro a b h
  exact (Functor.congr_hom h (homOfLE (show (0 : Fin 2) ≤ 1 by decide))).trans
    ((Category.id_comp _).trans (Category.comp_id _))

/-- The 2-simplex of `f`, `g` and an isomorphism `a : h ⟶ f ≫ g` determines `a`. -/
theorem triangle_injective {X Y Z : PrOp.Fam.{w} k} (f : X ⟶ Y) (g : Y ⟶ Z) {h : X ⟶ Z}
    {a b : h ⟶ f ≫ g} (hab : triangle f g a = triangle f g b) : a = b :=
  homEdge_injective (CoherentNerve.triangle_injective f g _ _ hab)

/-- The 2-simplex of `PrOp k` given by an isomorphism `p` from a morphism of families `e` to a
morphism `h` with the same origin `X` and end `Y`: its edge from the vertex `0` to the vertex
`1` is `h`, its edge from `1` to `2` is the identity of `Y`, its edge from `0` to `2` is `e`,
and `p` is its homotopy. -/
noncomputable def homotopy {X Y : PrOp.Fam.{w} k} {e h : X ⟶ Y} (p : e ⟶ h) :
    (PrOp.{w} k) _⦋2⦌ :=
  triangle h (𝟙 Y) (h := e) p

/-- The 2-simplex of an isomorphism `p : e ⟶ h` determines `p`. -/
theorem homotopy_injective {X Y : PrOp.Fam.{w} k} {e h : X ⟶ Y} {p q : e ⟶ h}
    (hpq : homotopy p = homotopy q) : p = q :=
  triangle_injective h (𝟙 Y) hpq

/-- Two 2-simplices `S` and `T` of `PrOp k` *present the isomorphism* `c` from a morphism of
families `e : X ⟶ Z` to a composite `f ≫ g`: the simplex `S` has the edges `f` and `g`, so
that it carries an isomorphism `a` from its third edge `h` to `f ≫ g`; the simplex `T` is
the homotopy of an isomorphism `p` from `e` to `h`; and `c` is `p` followed by `a`. -/
def IsCompositeCell (S T : (PrOp.{w} k) _⦋2⦌) {X Y Z : PrOp.Fam.{w} k} (f : X ⟶ Y) (g : Y ⟶ Z)
    {e : X ⟶ Z} (c : e ⟶ f ≫ g) : Prop :=
  ∃ (h : X ⟶ Z) (a : h ⟶ f ≫ g) (p : e ⟶ h), S = triangle f g a ∧ T = homotopy p ∧ p ≫ a = c

/-- The isomorphism that two 2-simplices present is unique. -/
theorem IsCompositeCell.unique {S T : (PrOp.{w} k) _⦋2⦌} {X Y Z : PrOp.Fam.{w} k} {f : X ⟶ Y}
    {g : Y ⟶ Z} {e : X ⟶ Z} {c c' : e ⟶ f ≫ g} (hc : IsCompositeCell S T f g c)
    (hc' : IsCompositeCell S T f g c') : c = c' := by
  obtain ⟨h, a, p, hS, hT, rfl⟩ := hc
  obtain ⟨h', a', p', hS', hT', rfl⟩ := hc'
  obtain rfl : h = h' := edge_injective
    ((δ_one_triangle f g a).symm.trans ((congrArg _ (hS.symm.trans hS')).trans
      (δ_one_triangle f g a')))
  obtain rfl : a = a' := triangle_injective f g (hS.symm.trans hS')
  obtain rfl : p = p' := homotopy_injective (hT.symm.trans hT')
  rfl

/-- Three 2-simplices `S`, `S'` and `T` of `PrOp k` *present the isomorphism* `c` from a
composite `f ≫ g` to a composite `f' ≫ g'`: the simplex `S` has the edges `f` and `g`, so that
it carries an isomorphism `a` from its third edge to `f ≫ g`, and `S'` and the homotopy `T`
present the isomorphism `a` followed by `c`. -/
def IsComparisonCell (S S' T : (PrOp.{w} k) _⦋2⦌) {X Y Y' Z : PrOp.Fam.{w} k} (f : X ⟶ Y)
    (g : Y ⟶ Z) (f' : X ⟶ Y') (g' : Y' ⟶ Z) (c : f ≫ g ⟶ f' ≫ g') : Prop :=
  ∃ (h : X ⟶ Z) (a : h ⟶ f ≫ g), S = triangle f g a ∧ IsCompositeCell S' T f' g' (a ≫ c)

/-- The triangles of two composites and the homotopy of an isomorphism between them present
this isomorphism. -/
theorem isComparisonCell_triangle {X Y Y' Z : PrOp.Fam.{w} k} (f : X ⟶ Y) (g : Y ⟶ Z)
    (f' : X ⟶ Y') (g' : Y' ⟶ Z) (c : f ≫ g ⟶ f' ≫ g') :
    IsComparisonCell (triangle f g (𝟙 _)) (triangle f' g' (𝟙 _)) (homotopy c) f g f' g' c :=
  ⟨_, 𝟙 _, rfl, _, 𝟙 _, c, rfl, rfl, (Category.comp_id c).trans (Category.id_comp c).symm⟩

/-- The isomorphism between two composites that three 2-simplices present is unique. -/
theorem IsComparisonCell.unique {S S' T : (PrOp.{w} k) _⦋2⦌} {X Y Y' Z : PrOp.Fam.{w} k}
    {f : X ⟶ Y} {g : Y ⟶ Z} {f' : X ⟶ Y'} {g' : Y' ⟶ Z} {c c' : f ≫ g ⟶ f' ≫ g'}
    (hc : IsComparisonCell S S' T f g f' g' c) (hc' : IsComparisonCell S S' T f g f' g' c') :
    c = c' := by
  obtain ⟨h, a, hS, hT⟩ := hc
  obtain ⟨h', a', hS', hT'⟩ := hc'
  obtain rfl : h = h' := edge_injective
    ((δ_one_triangle f g a).symm.trans ((congrArg _ (hS.symm.trans hS')).trans
      (δ_one_triangle f g a')))
  obtain rfl : a = a' := triangle_injective f g (hS.symm.trans hS')
  exact (cancel_epi a).1 (hT.unique hT')

end PrOp

end PrTensor
