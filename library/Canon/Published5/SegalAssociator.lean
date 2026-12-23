/-
The associativity isomorphism of a symmetric monoidal bicategory in Segal form.
-/
import Canon.Lemmas.HigherCat.GammaDiagramMonoidal
import Canon.StatementNotions.Trifunctor

/-!
# The associativity isomorphism of a symmetric monoidal bicategory in Segal form

A symmetric monoidal bicategory can be given in Segal form, as a functor `P` from Segal's category
`Γ` to bicategories: the objects over `⟨m⟩` are the `m`-tuples of objects of `P⟨1⟩`, together with
their products. The 1-morphisms between two objects over `⟨m⟩` are then the `m`-tuples of
1-morphisms, together with their tensor products. This file compares the two bracketings of the
tensor product of three 1-morphisms.

## Main definitions

* `Published5.GammaUnder.tensor`: the tensor product of a diagram of categories under `⟨m⟩`.
* `Published5.GammaUnder.associator`: its associativity isomorphism.
* `Published5.homDiagram T T'`: the diagram of the 1-morphisms between two objects.
* `Published5.segalAssociator hP T T'`: the associativity isomorphism of their tensor product.
-/

universe w v u

open CategoryTheory CategoryTheory.Prod Bicategory HigherCat StatementNotions

noncomputable section

namespace Published5

/-- A family of two objects is a pair. -/
theorem isEquivalence_eval₂ (B : Fin 2 → Type*) [∀ i, Category (B i)] :
    ((Pi.eval B 0).prod' (Pi.eval B 1)).IsEquivalence where
  faithful := ⟨fun h => funext (Fin.forall_fin_two.2 ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩)⟩
  full := ⟨fun u => ⟨Fin.cons u.1 (Fin.cons u.2 finZeroElim), rfl⟩⟩
  essSurj := ⟨fun X => ⟨Fin.cons X.1 (Fin.cons X.2 finZeroElim), ⟨Iso.refl _⟩⟩⟩

/-- A family of three objects is a triple. -/
theorem isEquivalence_eval₃ (B : Fin 3 → Type*) [∀ i, Category (B i)] :
    (((Pi.eval B 0).prod' (Pi.eval B 1)).prod' (Pi.eval B 2)).IsEquivalence where
  faithful := ⟨fun h => funext (Fin.forall_fin_succ.2 ⟨congrArg (fun u => u.1.1) h,
    Fin.forall_fin_two.2 ⟨congrArg (fun u => u.1.2) h, congrArg Prod.snd h⟩⟩)⟩
  full := ⟨fun u => ⟨Fin.cons u.1.1 (Fin.cons u.1.2 (Fin.cons u.2 finZeroElim)), rfl⟩⟩
  essSurj := ⟨fun X =>
    ⟨Fin.cons X.1.1 (Fin.cons X.1.2 (Fin.cons X.2 finZeroElim)), ⟨Iso.refl _⟩⟩⟩

/-! ### Diagrams of categories under `⟨m⟩` -/

namespace GammaUnder

variable {m : SegalGamma} (H : Under m ⥤ Cat.{v, u}) {j k l : ℕ}

/-- The functor of a morphism `g` of `Γ` with `a ≫ g = b`. -/
abbrev map {a : @Quiver.Hom SegalGamma _ m k} {b : @Quiver.Hom SegalGamma _ m l}
    (g : @Quiver.Hom SegalGamma _ k l) (h : a ≫ g = b) : H.obj (.mk a) ⥤ H.obj (.mk b) :=
  (H.map (Under.homMk g h)).toFunctor

/-- The *Segal condition*: the value at a map `a` to `⟨k⟩` is the product of the values at its `k`
components, up to equivalence. -/
def IsSegal : Prop :=
  ∀ ⦃k : ℕ⦄ (a : @Quiver.Hom SegalGamma _ m k),
    (Functor.pi' fun i => map H (a := a) (SegalGamma.segalMorphism k i) rfl).IsEquivalence

variable {a b c ab bc abc : @Quiver.Hom SegalGamma _ m (1 : ℕ)}

/-- The functor that sends an object over `a + b` to its two components. -/
abbrev pair (s : GammaSplit a b ab) : H.obj (.mk s.map) ⥤ ↥(H.obj (.mk a)) × ↥(H.obj (.mk b)) :=
  (map H (SegalGamma.segalMorphism 2 0) s.fst_eq).prod'
    (map H (SegalGamma.segalMorphism 2 1) s.snd_eq)

variable {H}

theorem map_comp_map {x : @Quiver.Hom SegalGamma _ m j} {y : @Quiver.Hom SegalGamma _ m k}
    {z : @Quiver.Hom SegalGamma _ m l} {f : @Quiver.Hom SegalGamma _ j k}
    {g : @Quiver.Hom SegalGamma _ k l} {fg : @Quiver.Hom SegalGamma _ j l} (e : f ≫ g = fg)
    (hf : x ≫ f = y) (hg : y ≫ g = z) (h : x ≫ fg = z) :
    map H f hf ⋙ map H g hg = map H fg h := by
  subst e hf hg
  exact (congrArg Cat.Hom.toFunctor (H.map_comp _ _)).symm

section Tensor

variable {g : @Quiver.Hom SegalGamma _ m k} {x y z : @Quiver.Hom SegalGamma _ k (1 : ℕ)}

/-- The sum is determined by the two components. -/
theorem comp_sum_eq (r : GammaSplit x y z) (s : GammaSplit a b ab) (hx : g ≫ x = a)
    (hy : g ≫ y = b) : g ≫ z = ab := by
  subst hx hy
  refine SegalGamma.hom_ext fun i => ?_
  have h₁ := r.values (g.hom.toFun i)
  have h₂ := s.values i
  have key : ∀ x y z w : Fin 2, (x = 0 ∧ z = y ∨ y = 0 ∧ z = x) →
    (x = 0 ∧ w = y ∨ y = 0 ∧ w = x) → z = w := by decide
  exact key _ _ _ _ h₁ h₂

variable (hH : IsSegal H)
include hH

theorem isEquivalence_pair (s : GammaSplit a b ab) : (pair H s).IsEquivalence := by
  obtain ⟨f, rfl, rfl, rfl⟩ := s
  have := hH f
  have := isEquivalence_eval₂ fun i => ↥(H.obj (.mk (f ≫ SegalGamma.segalMorphism 2 i)))
  exact Functor.isEquivalence_trans
    (Functor.pi' fun i => map H (a := f) (SegalGamma.segalMorphism 2 i) rfl)
    ((Pi.eval _ 0).prod' (Pi.eval _ 1))

/-- The *tensor product*: the inverse of the functor to the pairs, followed by the fold map. -/
def tensor (s : GammaSplit a b ab) : ↥(H.obj (.mk a)) × ↥(H.obj (.mk b)) ⥤ H.obj (.mk ab) :=
  have := isEquivalence_pair hH s
  (pair H s).asEquivalence.inverse ⋙ map H gammaFold s.fold_eq

/-- The tensor product of the images of an object under `x` and `y` is its image under `x + y`. -/
def tensorIso (r : GammaSplit x y z) (s : GammaSplit a b ab) (hx : g ≫ x = a) (hy : g ≫ y = b) :
    (map H x hx).prod' (map H y hy) ⋙ tensor hH s ≅ map H z (comp_sum_eq r s hx hy) :=
  have := isEquivalence_pair hH s
  have e : g ≫ r.map = s.map := (r.comp g hx hy (comp_sum_eq r s hx hy)).map_eq s
  have h : (map H x hx).prod' (map H y hy) = map H r.map e ⋙ pair H s :=
    (congrArg₂ Functor.prod' (map_comp_map r.fst_eq _ _ _) (map_comp_map r.snd_eq _ _ _)).symm
  eqToIso (by rw [h]; rfl) ≪≫
    Functor.isoWhiskerLeft (map H r.map e) (Functor.isoWhiskerRight
      (pair H s).asEquivalence.unitIso.symm (map H gammaFold s.fold_eq)) ≪≫
    eqToIso (map_comp_map r.fold_eq _ _ _)

/-- The functor `(f, g, h) ↦ (f ⊗ g) ⊗ h`. -/
abbrev leftTensor (s : GammaSplit a b ab) (t : GammaSplit ab c abc) :
    (↥(H.obj (.mk a)) × ↥(H.obj (.mk b))) × ↥(H.obj (.mk c)) ⥤ H.obj (.mk abc) :=
  (tensor hH s).prod (𝟭 _) ⋙ tensor hH t

/-- The functor `(f, g, h) ↦ f ⊗ (g ⊗ h)`. -/
abbrev rightTensor (s : GammaSplit b c bc) (t : GammaSplit a bc abc) :
    (↥(H.obj (.mk a)) × ↥(H.obj (.mk b))) × ↥(H.obj (.mk c)) ⥤ H.obj (.mk abc) :=
  prod.associator _ _ _ ⋙ (𝟭 _).prod (tensor hH s) ⋙ tensor hH t

end Tensor

open SegalDiagram

variable (H) {g : @Quiver.Hom SegalGamma _ m (3 : ℕ)} (ha : g ≫ SegalGamma.segalMorphism 3 0 = a)
  (hb : g ≫ SegalGamma.segalMorphism 3 1 = b) (hc : g ≫ SegalGamma.segalMorphism 3 2 = c)

/-- The functor that sends an object over `⟨3⟩` to its three components. -/
abbrev triple : H.obj (.mk g) ⥤ (↥(H.obj (.mk a)) × ↥(H.obj (.mk b))) × ↥(H.obj (.mk c)) :=
  ((map H _ ha).prod' (map H _ hb)).prod' (map H _ hc)

variable {H} (hH : IsSegal H)
include hH

theorem isEquivalence_triple : (triple H ha hb hc).IsEquivalence := by
  subst ha hb hc
  have := hH g
  have := isEquivalence_eval₃ fun i => ↥(H.obj (.mk (g ≫ SegalGamma.segalMorphism 3 i)))
  exact Functor.isEquivalence_trans
    (Functor.pi' fun i => map H (a := g) (SegalGamma.segalMorphism 3 i) rfl)
    (((Pi.eval _ 0).prod' (Pi.eval _ 1)).prod' (Pi.eval _ 2))

/-- The tensor product of three images of an object, bracketed to the left, is its image under the
sum. -/
def leftIso (s : GammaSplit a b ab) (t : GammaSplit ab c abc) :
    triple H ha hb hc ⋙ leftTensor hH s t ≅
      map H _ (comp_sum_eq split₁₂₃ t (comp_sum_eq split₁₂ s ha hb) hc) :=
  Functor.isoWhiskerRight ((prodFunctorToFunctorProd _ _ _).mapIso
    ((tensorIso hH split₁₂ s ha hb).prod (Iso.refl (map H _ hc)))) (tensor hH t) ≪≫
      tensorIso hH split₁₂₃ t _ hc

/-- The tensor product of three images of an object, bracketed to the right, is its image under the
sum. -/
def rightIso (s : GammaSplit b c bc) (t : GammaSplit a bc abc) :
    triple H ha hb hc ⋙ rightTensor hH s t ≅
      map H _ (comp_sum_eq split₁₂₃' t ha (comp_sum_eq split₂₃ s hb hc)) :=
  Functor.isoWhiskerRight ((prodFunctorToFunctorProd _ _ _).mapIso
    ((Iso.refl (map H _ ha)).prod (tensorIso hH split₂₃ s hb hc))) (tensor hH t) ≪≫
      tensorIso hH split₁₂₃' t ha _

/-- The associativity isomorphism `(f ⊗ g) ⊗ h ≅ f ⊗ (g ⊗ h)`. Up to isomorphism, a triple is given
by an object over `⟨3⟩`, and both sides are the image of this object under the sum. -/
def associator (s₁ : GammaSplit a b ab) (s₂ : GammaSplit ab c abc)
    (s₃ : GammaSplit b c bc) (s₄ : GammaSplit a bc abc) :
    leftTensor hH s₁ s₂ ≅ rightTensor hH s₃ s₄ :=
  have h := (exists_gammaTriple s₁ s₃ s₂ s₄).choose_spec
  have := isEquivalence_triple h.1 h.2.1 h.2.2.1 hH
  (triple H h.1 h.2.1 h.2.2.1).asEquivalence.congrLeft.inverse.preimageIso
    (leftIso h.1 h.2.1 h.2.2.1 hH s₁ s₂ ≪≫ (rightIso h.1 h.2.1 h.2.2.1 hH s₃ s₄).symm)

end GammaUnder

/-! ### The diagram of 1-morphisms -/

section HomFunctor

variable {A B C : Type*} [Bicategory A] [Bicategory B] [Bicategory C]

/-- The functor of a pseudofunctor `F` on 1-morphisms, from those of `x` to `x'` to those of `y` to
`y'`, where `y = F x` and `y' = F x'`. -/
def homFunctor (F : A ⥤ᵖ B) {x x' : A} {y y' : B} (h : F.obj x = y) (h' : F.obj x' = y') :
    (x ⟶ x') ⥤ (y ⟶ y') :=
  match y, y', h, h' with
  | _, _, rfl, rfl => F.mapFunctor x x'

theorem homFunctor_id {F : A ⥤ᵖ A} (hF : F = .id A) {x x' : A} (h : F.obj x = x)
    (h' : F.obj x' = x') : homFunctor F h h' = 𝟭 _ := by
  subst hF
  rfl

theorem homFunctor_comp (F : A ⥤ᵖ B) (G : B ⥤ᵖ C) {H : A ⥤ᵖ C} (hH : H = F.comp G) {x x' : A}
    {y y' : B} {z z' : C} (h : F.obj x = y) (h' : F.obj x' = y') (k : G.obj y = z)
    (k' : G.obj y' = z') (l : H.obj x = z) (l' : H.obj x' = z') :
    homFunctor H l l' = homFunctor F h h' ⋙ homFunctor G k k' := by
  subst h h' k k' hH
  rfl

end HomFunctor

variable {P : SegalGamma ⥤ Bicat.{w, v, u}}

/-- The 1-morphisms between two objects over `⟨m⟩`: at a map `a` of `Γ`, the category of the
1-morphisms from the image of `T` under `a` to the image of `T'`. -/
def homDiagram {m : SegalGamma} (T T' : P.obj m) : Under m ⥤ Cat.{w, v} where
  obj a := .of ((show P.obj m ⥤ᵖ P.obj a.right from P.map a.hom).obj T ⟶
    (show P.obj m ⥤ᵖ P.obj a.right from P.map a.hom).obj T')
  map {a b} f :=
    have h : Pseudofunctor.comp (P.map a.hom) (P.map f.right) = P.map b.hom :=
      (P.map_comp _ _).symm.trans (congrArg P.map (Under.w f))
    (homFunctor (P.map f.right) (congrArg (fun F : P.obj m ⥤ᵖ P.obj b.right => F.obj T) h)
      (congrArg (fun F : P.obj m ⥤ᵖ P.obj b.right => F.obj T') h)).toCatHom
  map_id _ := congrArg Functor.toCatHom (homFunctor_id (P.map_id _) _ _)
  map_comp f g := congrArg Functor.toCatHom
    (homFunctor_comp (P.map f.right) (P.map g.right) (P.map_comp _ _) _ _ _ _ _ _)

variable (hP : ∀ m : ℕ, Trifunctor.IsProduct fun i : Fin m => P.map (SegalGamma.segalMorphism m i))
include hP

/-- The 1-morphisms of a symmetric monoidal bicategory satisfy the Segal condition. -/
theorem isSegal_homDiagram {m : SegalGamma} (T T' : P.obj m) :
    GammaUnder.IsSegal (homDiagram T T') := by
  intro k a
  have key {A : Bicat.{w, v, u}} (F : Fin k → A ⥤ᵖ P.obj (1 : ℕ)) {x x' : A}
      (hF : (Functor.pi' fun i => (F i).mapFunctor x x').IsEquivalence)
      {y y' : Fin k → P.obj (1 : ℕ)} (h : ∀ i, (F i).obj x = y i) (h' : ∀ i, (F i).obj x' = y' i) :
      (Functor.pi' fun i => homFunctor (F i) (h i) (h' i)).IsEquivalence := by
    obtain rfl : _ = y := funext h
    obtain rfl : _ = y' := funext h'
    exact hF
  exact key _ ((hP k).1 _ _) _ _

open GammaUnder in
/-- The *associativity isomorphism* `(f ⊗ g) ⊗ h ≅ f ⊗ (g ⊗ h)` of the tensor product of a symmetric
monoidal bicategory `P` in Segal form, natural in the three 1-morphisms `f`, `g` and `h`. An object
`T` over `⟨m⟩` has `m` labels, and its image under a map `a : ⟨m⟩ ⟶ ⟨1⟩` is the product of those
that `a` keeps. The maps `a`, `b` and `c` keep disjoint sets of labels, and `f`, `g` and `h` go from
the three images of `T` to those of `T'`. Together they are a 1-morphism over `⟨3⟩`, up to
isomorphism, and both bracketings of their tensor product are isomorphic to its image under the map
that folds `⟨3⟩` to `⟨1⟩`.

See more: G. Segal, Categories and cohomology theories, §2
Convention: Segal has categories, their objects being multiplied; here the values are bicategories, and `f`, `g` and `h` are 1-morphisms. The tensor product is taken with a chosen inverse of each Segal functor; other inverses give isomorphic tensor products. -/
def segalAssociator {m : ℕ} (T T' : P.obj m) {a b c ab bc abc : @Quiver.Hom SegalGamma _ m (1 : ℕ)}
    (s₁ : GammaSplit a b ab) (s₂ : GammaSplit ab c abc) (s₃ : GammaSplit b c bc)
    (s₄ : GammaSplit a bc abc) :
    leftTensor (isSegal_homDiagram hP T T') s₁ s₂ ≅
      rightTensor (isSegal_homDiagram hP T T') s₃ s₄ :=
  associator (isSegal_homDiagram hP T T') s₁ s₂ s₃ s₄

end Published5
