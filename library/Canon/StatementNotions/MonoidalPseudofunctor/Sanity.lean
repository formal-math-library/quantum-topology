/-
Tests of monoidal pseudofunctors.
-/
import Canon.Lemmas.HigherCat.BarGammaMonoidal
import Canon.Lemmas.HigherCat.OrderedGammaExtComplete
import Canon.Lemmas.StatementNotions.HomotopyBicategory.BarLabels
import Canon.Lemmas.StatementNotions.Tricategory.DeloopingClasses
import Canon.Lemmas.StatementNotions.Tricategory.LabelledDelooping
import Canon.Lemmas.StatementNotions.Tricategory.TripleNerve
import Canon.Lemmas.StatementNotions.Trifunctor.BarConstruction
import Canon.Lemmas.StatementNotions.Trifunctor.DegreeFunctions
import Canon.Lemmas.StatementNotions.Trifunctor.MonoidalAction
import Canon.Lemmas.StatementNotions.Trifunctor.MonoidalCategory
import Canon.Lemmas.StatementNotions.Trifunctor.SymmetricCocycles
import Canon.StatementNotions.MonoidalPseudofunctor

/-!
# Tests of monoidal pseudofunctors

The strings of elements of a monoid are a weak monoid without morphisms. Out of it, the monoidal
pseudofunctors are those that underlie the monoidal homomorphisms of monoidal bicategories, and a
map of monoids is monoidal precisely if it is a homomorphism. Between monoidal categories, the
monoidal pseudofunctors are the monoidal functors. In general, a monoidal pseudofunctor respects the
products of objects up to a natural equivalence, and on classes of 1-morphisms it is a monoidal
functor. To a 2-category without parallel cells, the unit and the products of objects are the only
conditions. A cocycle on a commutative monoid, as a pseudofunctor on the category with one object,
is monoidal precisely if it is symmetric. The homotopy 2-category of an ordered commutative monoid
has the products of this monoid, in the order of the edges, and its inequalities as 1-morphisms. The
2-morphisms of the twofold delooping of a commutative monoid are its elements, with sums as
products.
-/

namespace StatementNotions.MonoidalPseudofunctorTests

universe u v w v' u' w' u₀ t

noncomputable section

open CategoryTheory Bicategory Opposite Simplicial HigherCat HigherCat.SegalDiagram CobordismLurie
open FieldTheoryResults FieldTheoryResults.ConcreteTwoCategory HomotopyTwoCategory OneLabel AlgebraicTricategory
open scoped Pseudofunctor.StrongTrans

/-! ### Weak monoids -/

section WeakMonoids

/-- **Without morphisms, a weak monoid is a simplicial set with bijective Segal maps.** -/
theorem exists_weakMonoid_iff (X : SSet.{t}) :
    (∃ P : WeakMonoid, P.toFunctor = X ⋙ typeToCat ⋙ locallyDiscrete) ↔
      ∀ n, Function.Bijective fun (x : X _⦋n⦌) (i : Fin n) =>
        X.map (SimplexCategory.mkOfSucc i).op x := by
  refine ⟨?_, fun h => ⟨⟨_, fun m => Trifunctor.isSegal_diagram h (loops m)⟩, rfl⟩⟩
  rintro ⟨⟨_, h⟩, rfl⟩ n
  refine ⟨fun x y hxy => ?_, fun f => ?_⟩
  · have h := (h n).1 (⟨⟨x⟩⟩ : LocallyDiscrete (Discrete (X _⦋n⦌))) ⟨⟨y⟩⟩
    obtain ⟨f, -⟩ := h.essSurj.mem_essImage fun i => ⟨⟨⟨congrFun hxy i⟩⟩⟩
    exact Discrete.eq_of_hom f.as
  · obtain ⟨⟨⟨x⟩⟩, hx⟩ := (h n).2 fun i => ⟨⟨f i⟩⟩
    exact ⟨x, funext fun i => Discrete.eq_of_hom (hx i).choose.as⟩

/-- The strings of elements of a monoid, without morphisms. -/
abbrev monoidStrings (S : Type t) [Monoid S] : SimplexCategoryᵒᵖ ⥤ Bicat.{t, t, t} :=
  monoidNerve S ⋙ typeToCat ⋙ locallyDiscrete

/-- **The strings of elements of a monoid are a weak monoid.** -/
theorem exists_weakMonoid (S : Type t) [Monoid S] :
    ∃ P : WeakMonoid, P.toFunctor = monoidStrings S :=
  ⟨⟨_, fun m => Trifunctor.isSegal_monoidNerve S (loops m)⟩, rfl⟩

/-- A weak monoid has a unit. -/
theorem nonempty_zero (P : WeakMonoid.{w, v, u}) : Nonempty (P.toFunctor.obj (op ⦋0⦌)) :=
  ⟨((P.isProduct 0).2 fun i => i.elim0).choose⟩

/-- Any two objects of a weak monoid have a product: they are the outer faces of a triangle. -/
theorem exists_triangle (P : WeakMonoid.{w, v, u}) (x y : P.toFunctor.obj (op ⦋1⦌)) :
    ∃ z : P.toFunctor.obj (op ⦋2⦌),
      Equivalent _ ((P.toFunctor.map (SimplexCategory.δ (2 : Fin 3)).op).obj z) x ∧
        Equivalent _ ((P.toFunctor.map (SimplexCategory.δ (0 : Fin 3)).op).obj z) y := by
  obtain ⟨z, hz⟩ := (P.isProduct 2).2 ![x, y]
  have h₂ : SimplexCategory.mkOfSucc (0 : Fin 2) = SimplexCategory.δ 2 := by decide
  have h₀ : SimplexCategory.mkOfSucc (1 : Fin 2) = SimplexCategory.δ 0 := by decide
  exact ⟨z, h₂ ▸ hz 0, h₀ ▸ hz 1⟩

/-- A constant diagram of two points is no weak monoid: there is no unit. -/
theorem not_exists_const : ¬ ∃ P : WeakMonoid, P.toFunctor =
    (Functor.const SimplexCategoryᵒᵖ).obj (Bicat.of (LocallyDiscrete (Discrete Bool))) := by
  rintro ⟨⟨_, h⟩, rfl⟩
  have h := (h 0).1 (⟨⟨false⟩⟩ : LocallyDiscrete (Discrete Bool)) ⟨⟨true⟩⟩
  obtain ⟨f, -⟩ := h.essSurj.mem_essImage fun t : Fin 0 => t.elim0
  exact Bool.false_ne_true (Discrete.eq_of_hom f.as)

/-- The strings of elements of an abelian group, as 2-morphisms: at `⦋m⦌` there are one object, one
1-morphism and the strings of `m` elements. -/
abbrev doubleStrings (M : Type t) [AddCommGroup M] : SimplexCategoryᵒᵖ ⥤ Bicat.{t, 0, 0} :=
  let labels : SimplexCategory ⥤ LabelledSimplex PUnit.{1} :=
    { obj a := loops a.len, map f := ⟨f, fun _ => rfl⟩ }
  labels.op ⋙ tripleNerve M

/-- **The elements of an abelian group are the 2-morphisms of a weak monoid** with one object and
one 1-morphism. -/
theorem exists_weakMonoid_doubleStrings (M : Type t) [AddCommGroup M] :
    ∃ P : WeakMonoid, P.toFunctor = doubleStrings M :=
  ⟨⟨_, fun m => isSegal_tripleNerve M (loops m)⟩, rfl⟩

/-- **The Segal maps are bijective on 2-morphisms.** A constant diagram with one object, one
1-morphism and several 2-morphisms is no weak monoid. -/
theorem not_exists_const_doubleDeloop (M : Type t) [AddCommGroup M] [Nontrivial M] :
    ¬ ∃ P : WeakMonoid, P.toFunctor =
      (Functor.const SimplexCategoryᵒᵖ).obj (Bicat.of (Bicategory.DoubleDeloop M)) := by
  rintro ⟨⟨_, h⟩, rfl⟩
  have h := (h 0).1 (⟨⟩ : Bicategory.DoubleDeloop M) ⟨⟩
  obtain ⟨x, y, hxy⟩ := exists_pair_ne M
  exact hxy (h.faithful.map_injective (X := (⟨⟩ : Bicategory.DoubleDeloop.Cell M)) (Y := ⟨⟩)
    (a₁ := x) (a₂ := y) (funext fun t : Fin 0 => t.elim0))

variable {n : ℕ} {T : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 2)} (hT : IsSymmetricMonoidal T)

/-- The objects at `⦋m⦌` are those of the homotopy 2-category of `T⟨m⟩`. -/
theorem homotopyWeakMonoid_obj (m : ℕ) : (homotopyWeakMonoid hT).toFunctor.obj (op ⦋m⦌) =
    .of (HomotopyBicategory (T.obj m) (hT.1 m)) :=
  rfl

/-- **The edges between successive vertices become the Segal maps.** -/
theorem homotopyWeakMonoid_map_mkOfSucc {m : ℕ} (i : Fin m) :
    (homotopyWeakMonoid hT).toFunctor.map (SimplexCategory.mkOfSucc i).op =
      (homotopyBicategories T hT.1).map (SegalGamma.segalMorphism m i) :=
  congrArg (homotopyBicategories T hT.1).map (ofSimplex_map_mkOfSucc i)

/-- **The long edge of a triangle becomes the product.** -/
theorem homotopyWeakMonoid_map_δ_one :
    (homotopyWeakMonoid hT).toFunctor.map (SimplexCategory.δ (1 : Fin 3)).op =
      (homotopyBicategories T hT.1).map gammaFold :=
  congrArg (homotopyBicategories T hT.1).map (SegalGamma.hom_ext (f := SegalGamma.ofSimplex.map
    (SimplexCategory.δ (1 : Fin 3)).op) (g := gammaFold) (by decide))

/-- The degenerate edge becomes the unit. -/
theorem homotopyWeakMonoid_map_σ_zero :
    (homotopyWeakMonoid hT).toFunctor.map (SimplexCategory.σ (0 : Fin 1)).op =
      (homotopyBicategories T hT.1).map gammaFromZero :=
  congrArg (homotopyBicategories T hT.1).map (SegalGamma.hom_ext (f := SegalGamma.ofSimplex.map
    (SimplexCategory.σ (0 : Fin 1)).op) (g := gammaFromZero) (by decide))

end WeakMonoids

section Ordered

variable {M : Type u} [CommMonoid M] [PartialOrder M] [MulLeftMono M]

variable (M) in
/-- An ordered commutative monoid as a monoidal 2-category. Its 1-morphisms are the inequalities. -/
abbrev ordered : WeakMonoid.{u, u, u} :=
  homotopyWeakMonoid (isSymmetricMonoidalComplete_orderedGammaExt M fun _ _ => le_antisymm).1

/-- The element on an edge of a string of elements. -/
abbrev element {m : ℕ} (e : ⦋1⦌ ⟶ ⦋m⦌) (z : (ordered M).toFunctor.obj (op ⦋m⦌)) : M :=
  orderedGamma.element (M := M) (((ordered M).toFunctor.map e.op).obj z).obj

/-- **In an ordered monoid, the product of objects is that of the monoid.** -/
theorem element_δ_one (z : (ordered M).toFunctor.obj (op ⦋2⦌)) :
    element (SimplexCategory.δ (1 : Fin 3)) z =
      element (SimplexCategory.δ (2 : Fin 3)) z * element (SimplexCategory.δ (0 : Fin 3)) z := by
  let c : MonoidChain M 2 := monoidNerve.chain (k := 2) z.obj
  have h (e : ⦋1⦌ ⟶ ⦋2⦌) : element e z = c.1 (e.toOrderHom 0) (e.toOrderHom 1) :=
    congrArg (fun c : MonoidChain M 1 => c.1 0 1) (MonoidChain.push_cutIndex e.toOrderHom c)
  rw [h, h, h]
  exact (c.apply_mul_apply (i := 0) (j := 1) (l := 2) (by decide) (by decide)).symm

/-- The entry number `i` of a string of elements: its image under the Segal map number `i`. -/
abbrev entry {m : ℕ} (i : Fin m) (z : (ordered M).toFunctor.obj (op ⦋m⦌)) : M :=
  orderedGamma.element (M := M) (NUpleSimplicialSpace.objMap (X := (orderedGammaExt M).obj m)
    ((orderedGammaExt M).map (SegalGamma.segalMorphism m i)) z.obj)

/-- **An edge of a string is the product of the entries that it passes.** So the entries are in the
order of the simplex: the first edge is the first entry. -/
theorem element_eq_prod {m : ℕ} (e : ⦋1⦌ ⟶ ⦋m⦌) (z : (ordered M).toFunctor.obj (op ⦋m⦌)) :
    element e z =
      ∏ i : Fin m with e.toOrderHom 0 < i.succ ∧ i.succ ≤ e.toOrderHom 1, entry i z := by
  let c : MonoidChain M m := monoidNerve.chain (k := m) z.obj
  have h : element e z = c.1 (e.toOrderHom 0) (e.toOrderHom 1) :=
    congrArg (fun c : MonoidChain M 1 => c.1 0 1) (MonoidChain.push_cutIndex e.toOrderHom c)
  rw [h, ← prod_steps_eq c.1 c.2.1 c.2.2, Finset.prod_filter]
  exact Finset.prod_congr rfl fun i _ =>
    if_congr Iff.rfl (MonoidChain.push_segalMorphism i c).symm rfl

/-- **There is a 1-morphism from a smaller element to a larger one.** -/
theorem nonempty_hom_of_le {x y : (ordered M).toFunctor.obj (op ⦋1⦌)}
    (h : orderedGamma.element (M := M) x.obj ≤ orderedGamma.element y.obj) : Nonempty (x ⟶ y) :=
  ⟨HomotopyBicategory.homMk (mapSpace.point
    (NUpleSimplicialSpace.ofSimplicial.obj (orderSpace (MonoidChain M 1))).extension.zeroSlice
    (orderNerve.edge (P := MonoidChain M 1) _ _
      ((MonoidChain.le_iff_one (orderNerve.pt (P := MonoidChain M 1) x.obj)
        (orderNerve.pt (P := MonoidChain M 1) y.obj)).2 h))
    (orderNerve.pt_injective (P := MonoidChain M 1) rfl)
    (orderNerve.pt_injective (P := MonoidChain M 1) rfl))⟩

/-- In an ordered set with identities as its only 2-morphisms, 1-morphisms are inequalities. -/
theorem le_of_arrow {P : Type u} [Preorder P]
    {a b : (NUpleSimplicialSpace.ofSimplicial.obj (orderSpace P)).extension.Obj}
    (f : ((NUpleSimplicialSpace.ofSimplicial.obj (orderSpace P)).extension.homSpace a b).Obj) :
    orderNerve.pt (P := P) a ≤ orderNerve.pt (P := P) b := by
  obtain ⟨e, ⟨p⟩, ⟨q⟩⟩ := mapSpace.exists_edges
    (NUpleSimplicialSpace.ofSimplicial.obj (orderSpace P)).extension.zeroSlice f
  let e' : Fin 2 →o P := e
  have hp : e' 0 = orderNerve.pt (P := P) a :=
    congrArg (orderNerve.pt (P := P)) (p.src_eq.symm.trans p.tgt_eq)
  have hq : e' 1 = orderNerve.pt (P := P) b :=
    congrArg (orderNerve.pt (P := P)) (q.src_eq.symm.trans q.tgt_eq)
  exact hp ▸ hq ▸ e'.monotone (Fin.zero_le 1)

/-- **There are no other 1-morphisms.** -/
theorem le_of_hom {x y : (ordered M).toFunctor.obj (op ⦋1⦌)} (f : x ⟶ y) :
    orderedGamma.element (M := M) x.obj ≤ orderedGamma.element y.obj :=
  (MonoidChain.le_iff_one _ _).1
    (le_of_arrow (P := MonoidChain M 1) (HomotopyBicategory.Hom.arrow f))

end Ordered

section TwofoldDelooping

/-- The pointed map of an edge of a simplex sends the elements that the edge passes to `1`. -/
theorem cutIndex_succ_eq_one_iff {m : ℕ} (e : Fin 2 →o Fin (m + 1)) (i : Fin m) :
    cutIndex e i.succ = 1 ↔ e 0 < i.succ ∧ i.succ ≤ e 1 := by
  have h : cutIndex e i.succ = Fin.ofNat 2 (Finset.univ.filter fun r => e r < i.succ).card := rfl
  have h' : e 0 ≤ e 1 := e.monotone (Fin.zero_le 1)
  rw [h, Finset.card_filter, Fin.sum_univ_two]
  by_cases h₀ : e 0 < i.succ <;> by_cases h₁ : e 1 < i.succ
  · simp [h₀, h₁]
  · simp [h₀, h₁, not_lt.1 h₁]
  · exact absurd (h'.trans_lt h₁) h₀
  · simp [h₀, h₁]

variable (A : Type u) [AddCommMonoid A]

/-- The twofold delooping of a commutative monoid as a monoidal 2-category. -/
abbrev twofoldDelooping : WeakMonoid.{u, u, u} :=
  homotopyWeakMonoid (n := 0) (isSymmetricMonoidal_barGamma (k := 0 + 2) A)

/-- **The 2-morphisms of a twofold delooping are the elements of the monoid, and their products are
the sums.** At `⦋m⦌`, the 2-morphisms are the strings of `m` elements. Vertical composition adds
them, and an edge adds the entries that it passes. -/
theorem exists_label :
    ∃ label : ∀ {m : ℕ} {a b : (twofoldDelooping A).toFunctor.obj (op ⦋m⦌)} {f g : a ⟶ b},
        (f ⟶ g) → Fin m → A,
      (∀ {m : ℕ} {a b : (twofoldDelooping A).toFunctor.obj (op ⦋m⦌)} (f g : a ⟶ b),
        Function.Bijective (label : (f ⟶ g) → Fin m → A)) ∧
      (∀ {m : ℕ} {a b : (twofoldDelooping A).toFunctor.obj (op ⦋m⦌)} {f g h : a ⟶ b}
        (φ : f ⟶ g) (ψ : g ⟶ h), label (φ ≫ ψ) = label φ + label ψ) ∧
      ∀ {m : ℕ} (e : ⦋1⦌ ⟶ ⦋m⦌) {a b : (twofoldDelooping A).toFunctor.obj (op ⦋m⦌)}
        {f g : a ⟶ b} (φ : f ⟶ g),
        label (m := 1) (((twofoldDelooping A).toFunctor.map e.op).map₂ φ) 0 =
          ∑ i with e.toOrderHom 0 < Fin.succ i ∧ Fin.succ i ≤ e.toOrderHom 1, label φ i :=
  ⟨BarLabels.label, BarLabels.label_bijective, BarLabels.label_comp, fun e _ _ _ _ φ =>
    (congrFun (BarLabels.label_map₂ φ (k := 1) (SegalGamma.ofSimplex.map e.op)) 0).trans
      ((Finset.sum_congr rfl fun i _ => if_congr (cutIndex_succ_eq_one_iff e.toOrderHom i) rfl
        rfl).trans (Finset.sum_filter _ _).symm)⟩

end TwofoldDelooping

/-! ### Monoidal pseudofunctors to monoidal bicategories -/

section Bicategories

variable {B : Type u} [Bicategory.{w, v} B] {M : MonoidalBicategory B}

/-- A monoidal bicategory is a tricategory with one object. -/
abbrev deloop (M : MonoidalBicategory B) : AlgebraicTricategory.{w, v, u, 0} :=
  indiscreteTricategory PUnit M

instance : Unique (deloop M).Obj := inferInstanceAs (Unique PUnit)

variable {P : WeakMonoid.{w', v', u'}} {F : P.toFunctor.obj (op ⦋1⦌) ⥤ᵖ B}

/-- The values of `F` on an edge of a simplex. -/
abbrev along {m : ℕ} (e : ⦋1⦌ ⟶ ⦋m⦌) (F : P.toFunctor.obj (op ⦋1⦌) ⥤ᵖ B) :
    P.toFunctor.obj (op ⦋m⦌) ⥤ᵖ B :=
  Pseudofunctor.comp (P.toFunctor.map e.op) F

/-- The pseudofunctor `x ↦ F x ⊗ G x`. -/
abbrev pointwise (M : MonoidalBicategory B) {A : Type*} [Bicategory A] (F G : A ⥤ᵖ B) : A ⥤ᵖ B :=
  (Trifunctor.diag A).toPseudofunctor.comp ((F.prod G).comp M.tensor)

/-- **Products are respected up to a natural equivalence** between `F x ⊗ F y` and `F (x ⊗ y)`. -/
theorem nonempty_equivalence (h : IsMonoidalPseudofunctor P (deloop M) F) :
    Nonempty (Bicategory.Equivalence
      (pointwise M (along (SimplexCategory.δ (2 : Fin 3)) F)
        (along (SimplexCategory.δ (0 : Fin 3)) F)) (along (SimplexCategory.δ (1 : Fin 3)) F)) := by
  obtain ⟨E, h⟩ := h
  obtain rfl := eq_of_heq h
  have h {i j : Fin 3} (ij : i ≤ j) (e : ⦋1⦌ ⟶ ⦋2⦌)
      (he : e = SimplexCategory.mkHom (Cocycle.two ij)) :
      along e (E.hom ⟨1, fun _ => ⟨⟩⟩ (i := 0) (j := 1) (Fin.zero_le 1)) = E.hom (loops 2) ij := by
    subst he
    exact E.hom_restrict (loops 2) (Cocycle.two ij) (i := (0 : Fin 2)) (j := (1 : Fin 2))
      (Fin.zero_le 1)
  have key {A : Type u'} [Bicategory.{w', v'} A] {F G H F' G' H' : A ⥤ᵖ B} (hF : F = F')
      (hG : G = G') (hH : H = H') (e : Bicategory.Equivalence (pointwise M F' G') H') :
      Nonempty (Bicategory.Equivalence (pointwise M F G) H) := by
    subst hF hG hH
    exact ⟨e⟩
  exact key (h (show (0 : Fin 3) ≤ 1 by decide) _ (by decide))
    (h (show (1 : Fin 3) ≤ 2 by decide) _ (by decide))
    (h (show (0 : Fin 3) ≤ 2 by decide) _ (by decide))
    (E.χ (loops 2) (show (0 : Fin 3) ≤ 1 by decide) (show (1 : Fin 3) ≤ 2 by decide))

/-- **The unit is respected** up to equivalence. -/
theorem equivalent_unit (h : IsMonoidalPseudofunctor P (deloop M) F)
    (z : P.toFunctor.obj (op ⦋0⦌)) : Equivalent B M.tensorUnit.unit
      ((along (SimplexCategory.σ (0 : Fin 1)) F : P.toFunctor.obj (op ⦋0⦌) ⥤ᵖ B).obj z) := by
  obtain ⟨E, h⟩ := h
  obtain rfl := eq_of_heq h
  have h : along (SimplexCategory.σ (0 : Fin 1))
      (E.hom ⟨1, fun _ => ⟨⟩⟩ (i := 0) (j := 1) (Fin.zero_le 1)) =
        E.hom (loops 0) (le_refl (0 : Fin 1)) :=
    (congrArg (fun e => along e _) (by decide)).trans (E.hom_restrict (loops 0)
      (Cocycle.two (le_refl (0 : Fin 1))) (i := (0 : Fin 2)) (j := (1 : Fin 2)) (Fin.zero_le 1))
  exact (congrArg (fun F : P.toFunctor.obj (op ⦋0⦌) ⥤ᵖ B =>
    Equivalent B M.tensorUnit.unit (F.obj z)) h).mpr (equivalent_obj (E.ι (loops 0) (0 : Fin 1)) z)

section Monoid

variable {T : Type t} {S : Submonoid (Function.End T)} {f : S → B}

/-- A monoid as a weak monoid without morphisms. -/
abbrev ofMonoid (S : Type t) [Monoid S] : WeakMonoid.{t, t, t} where
  toFunctor := monoidStrings S
  isProduct m := Trifunctor.isSegal_monoidNerve S (loops m)

/-- **Out of a monoid, the monoidal pseudofunctors are those that underlie monoidal homomorphisms of
monoidal bicategories.** -/
theorem nonempty_iff_exists_monoidalHomomorphism :
    Nonempty (IsMonoidalPseudofunctor (ofMonoid S) (deloop M)
        (ofFun fun x : (monoidNerve S) _⦋1⦌ => f (edge x (Fin.zero_le (1 : Fin 2))))) ↔
      ∃ H : MonoidalHomomorphism (monoidBicategory S) M, H.toPseudofunctor = ofFun f := by
  constructor
  · rintro ⟨E, hE⟩
    obtain ⟨a, ha⟩ := exists_monoidAction (S := S) E
    have hE := eq_of_heq hE
    refine (exists_monoidAction_iff (M := M) (ι := PUnit) ⟨⟩).1 ⟨a, funext fun g => (ha g).trans ?_⟩
    exact (congrArg (fun F : (monoidStrings S).obj (op ⦋1⦌) ⥤ᵖ B => F.obj ⟨⟨string₁ g⟩⟩) hE)
  · intro h
    obtain ⟨a, rfl⟩ := (exists_monoidAction_iff (M := M) (ι := PUnit) ⟨⟩).2 h
    exact ⟨⟨a.toTrifunctor, HEq.rfl⟩⟩

variable {T' : Type t} {N : Submonoid (Function.End T')} (φ : S → N)

instance : IsThin (LocallyDiscrete (Discrete N)) where
  hom_eq f g := by
    obtain ⟨⟨⟨h⟩⟩⟩ := f
    obtain ⟨⟨⟨h'⟩⟩⟩ := g
    rfl
  hom₂_eq _ _ := Subsingleton.elim _ _

instance (a b : (deloop (monoidBicategory N)).Obj) :
    IsThin ((deloop (monoidBicategory N)).Hom a b) :=
  inferInstanceAs (IsThin (LocallyDiscrete (Discrete N)))

/-- **A map of monoids is monoidal precisely if it is a homomorphism.** -/
theorem nonempty_iff_isHomomorphism :
    Nonempty (IsMonoidalPseudofunctor (ofMonoid S) (deloop (monoidBicategory N))
        (ofFun fun x : (monoidNerve S) _⦋1⦌ => ⟨⟨φ (edge x (Fin.zero_le (1 : Fin 2)))⟩⟩)) ↔
      φ 1 = 1 ∧ ∀ g h, φ (g * h) = φ g * φ h := by
  constructor
  · rintro ⟨h⟩
    refine ⟨?_, fun g g' => ?_⟩
    · obtain ⟨f, -⟩ := equivalent_unit h ⟨⟨string₀⟩⟩
      exact (Discrete.eq_of_hom f.as).symm
    · obtain ⟨e⟩ := nonempty_equivalence h
      exact (Discrete.eq_of_hom (e.hom.app ⟨⟨string₂ g g'⟩⟩).as).symm
  · rintro ⟨h₁, h₂⟩
    let obj (g : N) : LocallyDiscrete (Discrete N) := ⟨⟨g⟩⟩
    refine ⟨⟨Trifunctor.ofThin (Trifunctor.isSegal_monoidNerve S) (fun _ => ⟨⟩)
      (fun s _ _ ij x => ⟨⟨φ (edge x.as.as ij)⟩⟩) (fun s _ _ ij _ _ g => ?_) ?_ ?_ ?_, ?_⟩⟩
    · exact ⟨⟨⟨congrArg (fun x => φ (edge x ij)) (Discrete.eq_of_hom g.as)⟩⟩⟩
    · intro s m θ i j ij x
      rfl
    · intro s i j k ij jk x
      exact congrArg obj ((h₂ _ _).symm.trans (congrArg φ (edge_mul_edge _ ij jk)))
    · intro s i x
      exact congrArg obj (h₁.symm.trans (congrArg φ (edge_self _ i).symm))
    · exact heq_of_eq (IsThin.ext fun x => rfl)

end Monoid

end Bicategories

/-! ### Monoidal functors of monoidal categories -/

section Categories

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] {W : Type u'} [Category.{v'} W]
  [MonoidalCategory W]

variable (V) in
/-- A monoidal category as a weak monoid. -/
abbrev ofCategory : WeakMonoid.{v, v, max u v} where
  toFunctor := monoidalNerve V ⋙ locallyDiscrete
  isProduct := isProduct_monoidalNerve V

variable (W) in
/-- A monoidal category as a tricategory with one object. -/
def deloopCategory : AlgebraicTricategory.{v', v', u', 0} :=
  ofBicategory (MonoidalSingleObj W)

instance : Unique (deloopCategory W).Obj := inferInstanceAs (Unique PUnit)

/-- **Between monoidal categories, the monoidal pseudofunctors are the monoidal functors.** -/
theorem nonempty_iff_nonempty_monoidal (F : V ⥤ W) :
    Nonempty (IsMonoidalPseudofunctor (ofCategory V) (deloopCategory W)
        (NerveSimplex.edge _ (Fin.zero_le 1) ⋙ F : TensorString V 1 ⥤ W).toPseudofunctor) ↔
      Nonempty F.Monoidal :=
  Iff.trans ⟨fun ⟨E, h⟩ => ⟨E, eq_of_heq h⟩, fun ⟨E, h⟩ => ⟨⟨E, heq_of_eq h⟩⟩⟩
    (exists_trifunctor_iff_nonempty_monoidal F)

end Categories

/-! ### Monoidal pseudofunctors to homotopy 2-categories -/

section Dicategories

/-- The weak monoid under a symmetric monoidal 2-category in Segal form. -/
abbrev ofGamma (P : SegalGamma ⥤ Bicat.{w', v', u'}) (h : Trifunctor.IsSegal (oneLabel ⋙ P)) :
    WeakMonoid.{w', v', u'} where
  toFunctor := SegalGamma.ofSimplex ⋙ P
  isProduct m := h (loops m)

variable {P : SegalGamma ⥤ Bicat.{w', v', u'}} {h : Trifunctor.IsSegal (oneLabel ⋙ P)}
  {C : Dicategory smc.{u, v}} {F : P.obj (1 : ℕ) ⥤ᵖ HomotopyTwoCategory C}

/-- The functor on classes of 1-morphisms. -/
abbrev classFunctor (F : P.obj (1 : ℕ) ⥤ᵖ HomotopyTwoCategory C) :
    gammaLevel (P ⋙ HomotopyOneCategory.functor) 1 ⥤ DeloopingClasses C :=
  HomotopyOneCategory.map F

/-- **On classes of 1-morphisms, a monoidal pseudofunctor is a monoidal functor.** -/
theorem nonempty_monoidal (hP : SegalDiagram (P ⋙ HomotopyOneCategory.functor))
    (hF : IsMonoidalPseudofunctor (ofGamma P h) (delooping C) F) :
    letI := hP.monoidalCategory
    Nonempty (classFunctor F).Monoidal := by
  obtain ⟨M, hF⟩ := hF
  obtain rfl := eq_of_heq hF
  let S : SimplexReading (oneLabel ⋙ P ⋙ HomotopyOneCategory.functor)
    (TricategoryClasses (delooping C)) := M.classes
  exact S.nonempty_monoidal hP

/-- **To a 2-category without parallel cells, the unit and the products of objects are the only
conditions** on a pseudofunctor. -/
theorem nonempty_iff_of_isThin [IsThin (HomotopyTwoCategory C)] :
    Nonempty (IsMonoidalPseudofunctor (ofGamma P h) (delooping C) F) ↔
      RespectsProducts (𝒯 := delooping C) (a := ⟨⟩) F := by
  constructor
  · rintro ⟨M, hF⟩
    obtain rfl := eq_of_heq hF
    exact respectsProducts M
  · intro hF
    exact ⟨⟨hF.trifunctor h, heq_of_eq (hF.hom_trifunctor h)⟩⟩

end Dicategories

section Functions

variable {N Q : Type} [MulOne N] [CommMonoid Q] (d : N →* Q) {A : Type} [AddCommMonoid A]
  (φ : A → N)

/-- **A function is monoidal precisely if its degree is a homomorphism.** -/
theorem nonempty_ofFunction_iff :
    Nonempty (IsMonoidalPseudofunctor (ofGamma (elements A) (isSegal_bar A)) (delooping _)
        (ofFunction d φ)) ↔
      d (φ 0) = 1 ∧ ∀ a b, d (φ (a + b)) = d (φ a) * d (φ b) :=
  nonempty_iff_of_isThin.trans (respectsProducts_ofFunction_iff d φ)

end Functions

section Cocycles

variable {L : Type} [AddCommMonoid L] {A : Type} [CommGroup A] {c : L → L → A} (hc : IsCocycle c)

/-- **A cocycle is monoidal precisely if it is symmetric.** -/
theorem nonempty_cocycleFunctor_iff :
    Nonempty (IsMonoidalPseudofunctor (ofGamma (oneObject L) (isSegal_oneObject L)) (delooping _)
        (cocycleFunctor hc)) ↔ ∀ m n, c m n = c n m :=
  ⟨fun ⟨_, hM⟩ => comm_of_hom_eq hc (cellsLabelling A) (eq_of_heq hM), fun hs =>
    ⟨⟨symmetricTrifunctor hc (cellsLabelling A) _ hs,
      heq_of_eq (hom_symmetricTrifunctor hc _ _ hs)⟩⟩⟩

end Cocycles

end

end StatementNotions.MonoidalPseudofunctorTests
