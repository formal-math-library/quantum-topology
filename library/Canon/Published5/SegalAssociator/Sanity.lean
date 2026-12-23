/-
Tests of the associativity isomorphism of a symmetric monoidal bicategory in Segal form.
-/
import Canon.Lemmas.HigherCat.BarGammaMonoidal
import Canon.Lemmas.HigherCat.DeloopGamma
import Canon.Lemmas.Published5.SegalCoherence
import Canon.Lemmas.StatementNotions.Tricategory.CellMap
import Canon.Lemmas.StatementNotions.Trifunctor.SymmetricCocycles
import Canon.StatementNotions.HomotopyBicategoryMap.Diagram.Sanity

/-!
# Tests of the associativity isomorphism of a symmetric monoidal bicategory in Segal form

The isomorphism is the only one that compares both bracketings with the image of an object over
`⟨3⟩`, and it satisfies the pentagon identity. Over no label it makes the 1-morphisms a monoidal
category. The homotopy 2-categories of a symmetric monoidal 2-fold Segal space have one. In two
examples the tensor product is computed: it adds the elements of a commutative monoid, as
1-morphisms, and those of an abelian group, as 2-morphisms.
-/

namespace Published5.SegalAssociatorTests

universe w v u

open CategoryTheory CategoryTheory.Prod Bicategory HigherCat StatementNotions CobordismLurie
open GammaUnder SegalDiagram

/-- The condition on the empty tuples matters: there has to be an object over `⟨0⟩`. -/
theorem not_isSegal_pempty (m : SegalGamma) :
    ¬ IsSegal ((Functor.const (Under m)).obj (Cat.of (Discrete PEmpty.{1}))) := fun h => by
  have := h (k := 0) (SegalGamma.ofFun fun _ => 0)
  obtain ⟨⟨x⟩, -⟩ := (inferInstance : Functor.EssSurj (Functor.pi' fun i : Fin 0 =>
    GammaUnder.map ((Functor.const (Under m)).obj (Cat.of (Discrete PEmpty.{1})))
      (a := SegalGamma.ofFun fun _ => 0) (SegalGamma.segalMorphism 0 i) rfl)).mem_essImage
        fun i => i.elim0
  exact x.elim

/-- A diagram with the same two objects everywhere has no tensor product. -/
theorem not_isSegal_const (m : SegalGamma) :
    ¬ IsSegal ((Functor.const (Under m)).obj (Cat.of (Discrete Bool))) := fun h => by
  have := h (k := 2) (SegalGamma.ofFun fun _ => 0)
  obtain ⟨x, ⟨e⟩⟩ := (inferInstance : Functor.EssSurj (Functor.pi' fun i : Fin 2 =>
    GammaUnder.map ((Functor.const (Under m)).obj (Cat.of (Discrete Bool)))
      (a := SegalGamma.ofFun fun _ => 0) (SegalGamma.segalMorphism 2 i) rfl)).mem_essImage
        ![⟨false⟩, ⟨true⟩]
  exact Bool.false_ne_true
    ((Discrete.eq_of_hom (e.hom 0)).symm.trans (Discrete.eq_of_hom (e.hom 1)))

section Bicategory

variable {P : SegalGamma ⥤ Bicat.{w, v, u}} {m : ℕ}
  (hP : ∀ m : ℕ, Trifunctor.IsProduct fun i : Fin m => P.map (SegalGamma.segalMorphism m i))
  {T T' : P.obj m}

section Images

variable {a b c ab bc abc : @Quiver.Hom SegalGamma _ m (1 : ℕ)} (s₁ : GammaSplit a b ab)
  (s₂ : GammaSplit ab c abc) (s₃ : GammaSplit b c bc) (s₄ : GammaSplit a bc abc)
  {g : @Quiver.Hom SegalGamma _ m (3 : ℕ)} (ha : g ≫ SegalGamma.segalMorphism 3 0 = a)
  (hb : g ≫ SegalGamma.segalMorphism 3 1 = b) (hc : g ≫ SegalGamma.segalMorphism 3 2 = c)

/-- At the components of a 1-morphism over `⟨3⟩`, the isomorphism compares both bracketings with the
image of the 1-morphism. -/
theorem segalAssociator_hom_app (W : (homDiagram T T').obj (.mk g)) :
    let hH := isSegal_homDiagram hP T T'
    (segalAssociator hP T T' s₁ s₂ s₃ s₄).hom.app ((triple _ ha hb hc).obj W) ≫
        (rightIso ha hb hc hH s₃ s₄).hom.app W = (leftIso ha hb hc hH s₁ s₂).hom.app W :=
  associator_hom_app _ s₁ s₂ s₃ s₄ ha hb hc W

/-- No other natural isomorphism does. -/
theorem eq_segalAssociator
    (α : leftTensor (isSegal_homDiagram hP T T') s₁ s₂ ≅
      rightTensor (isSegal_homDiagram hP T T') s₃ s₄)
    (h : let hH := isSegal_homDiagram hP T T'; ∀ W, α.hom.app ((triple _ ha hb hc).obj W) ≫
      (rightIso ha hb hc hH s₃ s₄).hom.app W = (leftIso ha hb hc hH s₁ s₂).hom.app W) :
    α = segalAssociator hP T T' s₁ s₂ s₃ s₄ := by
  have hH := isSegal_homDiagram hP T T'
  have := isEquivalence_triple ha hb hc hH
  refine Iso.ext ((triple _ ha hb hc).asEquivalence.congrLeft.inverse.map_injective ?_)
  exact NatTrans.ext (funext fun W => (cancel_mono ((rightIso ha hb hc hH s₃ s₄).hom.app W)).1
    ((h W).trans (segalAssociator_hom_app hP s₁ s₂ s₃ s₄ ha hb hc W).symm))

end Images

/-- **The pentagon identity.** -/
theorem segalAssociator_pentagon
    {a b c d ab bc cd abc bcd abcd : @Quiver.Hom SegalGamma _ m (1 : ℕ)}
    (s₁ : GammaSplit a b ab) (s₂ : GammaSplit b c bc) (s₃ : GammaSplit c d cd)
    (t₁ : GammaSplit ab c abc) (t₂ : GammaSplit a bc abc) (t₃ : GammaSplit bc d bcd)
    (t₄ : GammaSplit b cd bcd) (u₁ : GammaSplit abc d abcd) (u₂ : GammaSplit a bcd abcd)
    (u₃ : GammaSplit ab cd abcd) (f g h k) :
    let hH := isSegal_homDiagram hP T T'
    (tensor hH u₁).map ((segalAssociator hP T T' s₁ t₁ s₂ t₂).hom.app ((f, g), h) ×ₘ 𝟙 k) ≫
        (segalAssociator hP T T' t₂ u₁ t₃ u₂).hom.app ((f, (tensor hH s₂).obj (g, h)), k) ≫
          (tensor hH u₂).map (𝟙 f ×ₘ (segalAssociator hP T T' s₂ t₃ s₃ t₄).hom.app ((g, h), k)) =
      (segalAssociator hP T T' t₁ u₁ s₃ u₃).hom.app (((tensor hH s₁).obj (f, g), h), k) ≫
        (segalAssociator hP T T' s₁ u₃ t₄ u₂).hom.app ((f, g), (tensor hH s₃).obj (h, k)) :=
  pentagon _ s₁ s₂ s₃ t₁ t₂ t₃ t₄ u₁ u₂ u₃ f g h k

/-- **Over no label, the 1-morphisms form a monoidal category with this associativity
isomorphism.** -/
theorem segalAssociator_splitZero {T T' : P.obj (0 : ℕ)}
    (f g h : (homDiagram T T').obj (.mk (fromZero 1))) :
    letI : MonoidalCategory ((homDiagram T T').obj (.mk (fromZero 1))) :=
      (segalDiagram_underZero (isSegal_homDiagram hP T T')).monoidalCategory
    (segalAssociator hP T T' splitZero splitZero splitZero splitZero).hom.app ((f, g), h) =
      (MonoidalCategory.associator f g h).hom :=
  associator_splitZero _ f g h

/-- The homotopy 2-categories of a symmetric monoidal 2-fold Segal space are a symmetric monoidal
2-category in Segal form. -/
theorem isProduct_homotopyBicategories {C : SegalGamma ⥤ NUpleSimplicialSpace.{u} 2}
    (hC : IsSymmetricMonoidal C) (m : ℕ) : Trifunctor.IsProduct fun i : Fin m =>
      (homotopyBicategories (n := 0) C hC.1).map (SegalGamma.segalMorphism m i) :=
  (HomotopyBicategoriesTests.segal hC m).symm

end Bicategory

section Order

theorem monotone_gammaPush {m k : ℕ} (f : Fin (m + 1) → Fin (k + 1)) :
    Monotone (gammaPush f : (Fin m → ℕ) → Fin k → ℕ) := fun a b h j =>
  Finset.sum_le_sum fun i _ => by
    split_ifs
    exacts [h i, le_rfl]

/-- The tuples of natural numbers, with one 1-morphism from each to every larger one. -/
def orderedTuples : SegalGamma ⥤ Bicat.{0, 0, 0} :=
  { obj m := .of (Fin m → ℕ)
    map f := Preord.ofHom ⟨gammaPush f.hom.toFun, monotone_gammaPush _⟩
    map_id _ := Preord.ext fun a => gammaPush_id a
    map_comp f g := Preord.ext fun a =>
      (gammaPush_comp f.hom.toFun g.hom.toFun g.hom.map_point a).symm : SegalGamma ⥤ Preord.{0} } ⋙
    preordToCat ⋙ locallyDiscrete

/-- The 1-morphisms go from the images of the first object to those of the second. -/
theorem nonempty_homDiagram_iff {m : ℕ} (x y : Fin m → ℕ) (a : @Quiver.Hom SegalGamma _ m (1 : ℕ)) :
    Nonempty ((homDiagram (P := orderedTuples) (m := m) ⟨x⟩ ⟨y⟩).obj (.mk a)) ↔
      gammaPush a.hom.toFun x ≤ gammaPush a.hom.toFun y :=
  ⟨fun ⟨f⟩ => leOfHom (X := Fin 1 → ℕ) f.as, fun h => ⟨⟨homOfLE (X := Fin 1 → ℕ) h⟩⟩⟩

end Order

section Monoid

open OneLabel

variable {L : Type} [AddCommMonoid L]

/-- A commutative monoid is a symmetric monoidal 2-category with one object. -/
theorem isProduct_oneObject (m : ℕ) :
    Trifunctor.IsProduct fun t : Fin m => (oneObject L).map (SegalGamma.segalMorphism m t) := by
  have e (t : Fin m) : oneLabel.map ((loops m).spineEdge t).op = SegalGamma.segalMorphism m t :=
    Eq.trans (congrArg (fun f => SegalGamma.ofSimplex.map (Quiver.Hom.op f))
      (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun j => by fin_cases j <;> rfl))))
        (arrowMap_succ t)
  exact (congrArg (fun f : ∀ _ : Fin m, (oneObject L).obj m ⟶ (oneObject L).obj (1 : ℕ) =>
    Trifunctor.IsProduct f) (funext fun t => congrArg (oneObject L).map (e t))).mp
      (isSegal_oneObject L (loops m))

variable {m : ℕ} (T T' : (oneObject L).obj m) {a b c ab bc abc : @Quiver.Hom SegalGamma _ m (1 : ℕ)}

/-- **The tensor product of its 1-morphisms is their sum.** -/
theorem element_tensor (s : GammaSplit a b ab) (f : (homDiagram T T').obj (.mk a))
    (g : (homDiagram T T').obj (.mk b)) :
    element ((tensor (isSegal_homDiagram isProduct_oneObject T T') s).obj (f, g)) =
      element f + element g := by
  have := isEquivalence_pair (isSegal_homDiagram isProduct_oneObject T T') s
  let W : (homDiagram T T').obj (.mk s.map) := ⟨(![element f, element g] : Fin 2 → L)⟩
  have h := gammaPush_arrowMap ![element f, element g]
  rw [arrowMap_fst, arrowMap_snd, arrowMap_fold] at h
  have h₀ : (GammaUnder.pair (homDiagram T T') s).obj W = (f, g) := by
    refine Prod.ext (Discrete.ext (funext fun j : Fin 1 => ?_))
      (Discrete.ext (funext fun j : Fin 1 => ?_)) <;> obtain rfl := Subsingleton.elim j 0
    exacts [h.1, h.2.1]
  rw [← h₀]
  exact (element_eq ((GammaUnder.map (homDiagram T T') gammaFold s.fold_eq).map
    ((GammaUnder.pair (homDiagram T T') s).asEquivalence.unitIso.inv.app W))).trans h.2.2

/-- The isomorphism goes from `(x + y) + z` to `x + (y + z)`. -/
theorem element_segalAssociator (s₁ : GammaSplit a b ab) (s₂ : GammaSplit ab c abc)
    (s₃ : GammaSplit b c bc) (s₄ : GammaSplit a bc abc) (f : (homDiagram T T').obj (.mk a))
    (g : (homDiagram T T').obj (.mk b)) (h : (homDiagram T T').obj (.mk c)) :
    let η := Arrow.mk
      ((segalAssociator isProduct_oneObject T T' s₁ s₂ s₃ s₄).hom.app ((f, g), h))
    element η.left = (element f + element g) + element h ∧
      element η.right = element f + (element g + element h) :=
  ⟨(element_tensor T T' s₂ _ h).trans (congrArg (· + element h) (element_tensor T T' s₁ f g)),
    (element_tensor T T' s₄ f _).trans (congrArg (element f + ·) (element_tensor T T' s₃ g h))⟩

end Monoid

section Cells

open Bicategory.DoubleDeloop

/-- An abelian group as a symmetric monoidal 2-category with one object and one 1-morphism: the
2-morphisms over `⟨m⟩` are the `m`-tuples of its elements. -/
def cells (A : Type) [AddCommGroup A] : SegalGamma ⥤ Bicat.{0, 0, 0} where
  obj m := .of (DoubleDeloop (Fin m → A))
  map {m _} f := CellMap.toPseudofunctor (X := DoubleDeloop (Fin m → A)) (A := Fin _ → A)
    { toFun η := gammaPush f.hom.toFun (val (Fin m → A) η)
      map_comp η θ := (gammaPushHom (M := A) f.hom.toFun).map_mul η θ
      map_whiskerLeft _ _ _ _ := rfl
      map_whiskerRight _ _ := rfl
      map_associator _ _ _ := (gammaPushHom (M := A) f.hom.toFun).map_one
      map_leftUnitor _ := (gammaPushHom (M := A) f.hom.toFun).map_one
      map_rightUnitor _ := (gammaPushHom (M := A) f.hom.toFun).map_one }
  map_id m := ext_of_val (fun η => gammaPush_id (val (Fin m → A) η)) (fun _ => rfl) fun _ _ => rfl
  map_comp {m _ l} f g := ext_of_val
    (fun η => (gammaPush_comp f.hom.toFun g.hom.toFun g.hom.map_point (val (Fin m → A) η)).symm)
    (fun _ => ((add_zero (M := Fin l → A) _).trans (gammaPushHom (M := A) _).map_one).symm)
    fun _ _ => ((add_zero (M := Fin l → A) _).trans (gammaPushHom (M := A) _).map_one).symm

variable {A : Type} [AddCommGroup A]

theorem isProduct_cells (m : ℕ) : Trifunctor.IsProduct fun i : Fin m =>
    (cells A).map (SegalGamma.segalMorphism m i) := by
  have h (i : Fin m) (a : Fin m → A) :
      gammaPush (SegalGamma.segalMorphism m i).hom.toFun a = fun _ : Fin 1 => a i :=
    funext fun j => gammaPush_segalMorphism m i a j
  refine ⟨fun a b => ⟨⟨fun {_ _ η θ} e => funext fun i => ?_⟩, ⟨fun η => ⟨fun i => η i 0, ?_⟩⟩,
    ⟨fun _ => ⟨⟨⟩, ⟨Iso.refl _⟩⟩⟩⟩, fun b => ⟨⟨⟩, fun i => ?_⟩⟩
  · exact congrFun ((h i η).symm.trans ((congrFun e i).trans (h i θ))) 0
  · refine funext fun i => (h i _).trans (funext fun j : Fin 1 => ?_)
    obtain rfl := Subsingleton.elim j 0
    rfl
  · exact ⟨⟨⟩, ⟨⟩, ⟨Iso.refl _⟩, ⟨Iso.refl _⟩⟩

variable {m : ℕ} {T T' : (cells A).obj m}
  {a b c ab bc abc : @Quiver.Hom SegalGamma _ m (1 : ℕ)} (s₁ : GammaSplit a b ab)
  (s₂ : GammaSplit ab c abc) (s₃ : GammaSplit b c bc) (s₄ : GammaSplit a bc abc)

/-- The element that a 2-morphism is. -/
def value {f g : (homDiagram T T').obj (.mk a)} (η : f ⟶ g) : A := val (Fin 1 → A) η 0

theorem value_comp {f g h : (homDiagram T T').obj (.mk a)} (η : f ⟶ g) (θ : g ⟶ h) :
    value (η ≫ θ) = value η + value θ := rfl

/-- The tensor product of 2-morphisms is their sum. -/
theorem value_tensor {f f' : (homDiagram T T').obj (.mk a)} {g g' : (homDiagram T T').obj (.mk b)}
    (s : GammaSplit a b ab) (η : f ⟶ f') (θ : g ⟶ g') :
    value ((tensor (isSegal_homDiagram isProduct_cells T T') s).map (η ×ₘ θ)) =
      value η + value θ := by
  let ζ : Fin 2 → A := ![value η, value θ]
  have h₀ : gammaPush (SegalGamma.segalMorphism 2 0).hom.toFun ζ = val (Fin 1 → A) η :=
    funext fun j => (gammaPush_segalMorphism 2 0 ζ j).trans (congrArg _ (Subsingleton.elim 0 j))
  have h₁ : gammaPush (SegalGamma.segalMorphism 2 1).hom.toFun ζ = val (Fin 1 → A) θ :=
    funext fun j => (gammaPush_segalMorphism 2 1 ζ j).trans (congrArg _ (Subsingleton.elim 0 j))
  have h₂ : gammaPush gammaFold.hom.toFun ζ 0 = value η + value θ := by
    simp [gammaPush, SegalGamma.ofFun, Fin.sum_univ_two, ζ]
  let t := tensorIso (isSegal_homDiagram isProduct_cells T T') split₂ s s.fst_eq s.snd_eq
  let W : (homDiagram T T').obj (.mk s.map) := Cell.mk (A := Fin 2 → A)
  have h := congrArg value (t.hom.naturality (X := W) (Y := W) ζ)
  rw [value_comp, value_comp, add_comm] at h
  have e := add_left_cancel h
  refine Eq.trans ?_ (e.trans h₂)
  exact congrArg (fun p : (Fin 1 → A) × (Fin 1 → A) => value ((tensor
    (isSegal_homDiagram isProduct_cells T T') s).map (X := (f, g)) (Y := (f', g')) p))
      (Prod.ext h₀ h₁).symm

/-- The chosen comparisons are all given by one element. -/
theorem value_tensorIso {k k' : ℕ} {g : @Quiver.Hom SegalGamma _ m k}
    {g' : @Quiver.Hom SegalGamma _ m k'} {x y z : @Quiver.Hom SegalGamma _ k (1 : ℕ)}
    {x' y' z' : @Quiver.Hom SegalGamma _ k' (1 : ℕ)}
    {a' b' ab' : @Quiver.Hom SegalGamma _ m (1 : ℕ)}
    (r : GammaSplit x y z) (s : GammaSplit a b ab) (hx : g ≫ x = a) (hy : g ≫ y = b)
    (r' : GammaSplit x' y' z') (s' : GammaSplit a' b' ab') (hx' : g' ≫ x' = a') (hy' : g' ≫ y' = b')
    (W : (homDiagram T T').obj (.mk g)) (W' : (homDiagram T T').obj (.mk g')) :
    value ((tensorIso (isSegal_homDiagram isProduct_cells T T') r s hx hy).hom.app W) =
      value ((tensorIso (isSegal_homDiagram isProduct_cells T T') r' s' hx' hy').hom.app W') := by
  have e := (r.comp g hx hy (comp_sum_eq r s hx hy)).map_eq s
  have e' := (r'.comp g' hx' hy' (comp_sum_eq r' s' hx' hy')).map_eq s'
  exact congrArg value (eq_of_heq ((tensorIso_heq _ r s hx hy e W).trans
    (tensorIso_heq _ r' s' hx' hy' e' W').symm))

include s₁ in
/-- The tensor product of two morphisms to images is their sum, up to one fixed element. -/
theorem exists_value_fold : ∃ κ : A, ∀ {k : ℕ} {g : @Quiver.Hom SegalGamma _ m k}
    {x y z : @Quiver.Hom SegalGamma _ k (1 : ℕ)} {a b ab : @Quiver.Hom SegalGamma _ m (1 : ℕ)}
    (r : GammaSplit x y z) (s : GammaSplit a b ab) (hx : g ≫ x = a) (hy : g ≫ y = b)
    {W : (homDiagram T T').obj (.mk g)} {u v} (i : u ⟶ (map (homDiagram T T') x hx).obj W)
    (j : v ⟶ (map (homDiagram T T') y hy).obj W),
    value (GammaUnder.fold (isSegal_homDiagram isProduct_cells T T') r s hx hy i j) =
      value i + value j + κ := by
  let W₀ : (homDiagram T T').obj (.mk s₁.map) := Cell.mk (A := Fin 2 → A)
  refine ⟨value ((tensorIso (isSegal_homDiagram isProduct_cells T T') split₂ s₁ s₁.fst_eq
    s₁.snd_eq).hom.app W₀), fun r s hx hy _ _ _ i j => ?_⟩
  exact (value_comp _ _).trans (congrArg₂ (· + ·) (value_tensor s i j)
    (value_tensorIso r s hx hy split₂ s₁ _ _ _ W₀))

/-- The associativity isomorphism is the element `0`. -/
theorem value_segalAssociator (X) :
    value ((segalAssociator isProduct_cells T T' s₁ s₂ s₃ s₄).hom.app X) = 0 := by
  obtain ⟨g, ha, hb, hc, -⟩ := exists_gammaTriple s₁ s₃ s₂ s₄
  let W : (homDiagram T T').obj (.mk g) := Cell.mk (A := Fin 3 → A)
  obtain ⟨κ, hκ⟩ := exists_value_fold (T := T) (T' := T') s₁
  let i : X.1.1 ⟶ (map (homDiagram T T') _ ha).obj W := (0 : Fin 1 → A)
  let j : X.1.2 ⟶ (map (homDiagram T T') _ hb).obj W := (0 : Fin 1 → A)
  let l : X.2 ⟶ (map (homDiagram T T') _ hc).obj W := (0 : Fin 1 → A)
  have key {α p p' q q' x y z : A} (h : α + p = q) (h₄ : p = x + p' + κ) (h₃ : p' = y + z + κ)
      (h₂ : q = q' + z + κ) (h₁ : q' = x + y + κ) : α = 0 := by
    subst h₄ h₃ h₂ h₁
    exact add_eq_right.1 (h.trans (by abel))
  exact key ((value_comp _ _).symm.trans (congrArg value (associator_fold _ s₁ s₂ s₃ s₄
    split₁₂ split₁₂₃ split₂₃ split₁₂₃' ha hb hc i j l)))
    (hκ split₁₂₃' s₄ ha _ i _) (hκ split₂₃ s₃ hb hc j l) (hκ split₁₂₃ s₂ _ hc _ l)
    (hκ split₁₂ s₁ ha hb i j)

/-- With the three 2-morphisms it gives their sum. -/
theorem value_map_comp_segalAssociator {f f' : (homDiagram T T').obj (.mk a)}
    {g g' : (homDiagram T T').obj (.mk b)} {h h' : (homDiagram T T').obj (.mk c)} (η : f ⟶ f')
    (θ : g ⟶ g') (ζ : h ⟶ h') :
    value ((leftTensor (isSegal_homDiagram isProduct_cells T T') s₁ s₂).map ((η ×ₘ θ) ×ₘ ζ) ≫
        (segalAssociator isProduct_cells T T' s₁ s₂ s₃ s₄).hom.app ((f', g'), h')) =
      value η + value θ + value ζ :=
  (value_comp _ _).trans ((congrArg (_ + ·) (value_segalAssociator s₁ s₂ s₃ s₄ _)).trans
    ((add_zero _).trans ((value_tensor s₂ _ ζ).trans (congrArg (· + _) (value_tensor s₁ η θ)))))

end Cells

end Published5.SegalAssociatorTests
