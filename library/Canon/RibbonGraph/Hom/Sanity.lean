import Canon.RibbonGraph.Hom
import Canon.RibbonGraph.Category.Sanity
import Canon.Lemmas.RibbonGraph.Eval.RibbonFunctor
import Canon.Lemmas.RibbonGraph.EvalLaws.PresentedEvaluation
import Canon.Lemmas.RibbonGraph.Surface.SkeinSquare

/-!
# Tests of the morphism of a ribbon diagram

The morphisms given by single diagrams are what the source builds its category from.

* Coefficients: as a linear combination of isomorphism classes, the morphism of a diagram has
  the class of the diagram with coefficient `1` and every other class with coefficient `0`, and
  every morphism is the linear combination of the morphisms of diagrams with its own
  coefficients. It is the linear combination `Diagram.toHom` by which the file of the category
  gives identities and composites. The tests of identities, composites and bases do not fix
  the coefficients: they also hold when every diagram is given a sign for each of its coupons.
* Identities and composites: the identity of an object is the morphism of every diagram of
  vertical ribbons, and the composite of the morphisms of two diagrams is the morphism of every
  stack of them.
* Linear combinations: the morphisms of diagrams, one for each isomorphism class, form a basis
  of every module of morphisms, and two diagrams give the same morphism exactly when they are
  isomorphic.
* Examples: a vertical ribbon, the empty diagram, a coupon. Zero, and a sum of two morphisms of
  diagrams, are not morphisms of diagrams. The morphism of one coupon between two ribbons
  remembers the colour of the coupon.
* Framings and directions: the morphism tells a twisted ribbon from an untwisted one and a
  ribbon between two coupons from the reversed ribbon.
* Proposition 1.8: a full linear functor to the colours, surjective on objects, takes the
  morphism of one coupon between two upward ribbons to the colour of the coupon.
  It sends two coupons joined by a ribbon to the composite of their colours, although with
  identities as colours this graph is not an identity of the category of diagrams.
* The ribbon structure: the tensor product of the morphisms of two diagrams is the morphism of
  a juxtaposition of them, and the braiding and the twist are the morphisms of the diagrams of
  crossing ribbons and of ribbons making a full turn. The dual of an object has the opposite
  directions, and the unit and the counit of the duality are the morphisms of the diagrams of
  caps and of cups.
* Crossings: two ribbons crossing twice in the same sense do not give an identity when the double
  braiding of their colours is not one.
* Surfaces: the square is the case of the open square of the plane among the oriented
  surfaces. The equivalence with the category of ribbon diagrams over that surface, and the
  functor induced by the inclusion of the open square into a larger open subset of the plane,
  send the morphism of a diagram to the morphism of the same diagram over the surface; the
  functor to the skein category of the open square sends it to the morphism of the skein
  category that the diagram gives.
-/

namespace RibbonGraphB

namespace HomSanity

open CategoryTheory MonoidalCategory Set
open scoped Manifold _root_.ContDiff

universe w v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

variable (k : Type w) [CommRing k]

/-! ### Coefficients -/

/-- As a linear combination of isomorphism classes of diagrams, the morphism of a diagram has
the class of that diagram with coefficient `1`. -/
theorem hom_apply_self (P Q : RibbonCat k C) (F : Diagram P Q) (f : RibbonCat.Hom k P Q)
    (hf : f = F.hom k) : f (Quot.mk _ F) = 1 := by
  subst hf
  exact CategorySanity.toHom_apply_self k F

/-- As a linear combination of isomorphism classes of diagrams, the morphism of a diagram has
the class of every diagram that is not isomorphic to it with coefficient `0`. -/
theorem hom_apply_of_not_isomorphic (P Q : RibbonCat k C) (F G : Diagram P Q)
    (h : ¬ F.Isomorphic G) (f : RibbonCat.Hom k P Q) (hf : f = F.hom k) :
    f (Quot.mk _ G) = 0 := by
  subst hf
  refine Finsupp.single_eq_of_ne fun h1 => h ?_
  exact (Equivalence.eqvGen_iff (Relation.EqvGen.is_equivalence Diagram.IsotopicB)).1
    (Quot.eqvGen_exact h1.symm)

/-- These coefficients determine the morphism of a diagram: it is the only linear combination of
isomorphism classes that has the class of the diagram with coefficient `1` and no other class. -/
theorem eq_hom_iff (P Q : RibbonCat k C) (F : Diagram P Q) (f : RibbonCat.Hom k P Q) :
    f = F.hom k ↔ f (Quot.mk _ F) = 1 ∧
      ∀ G : Diagram P Q, ¬ F.Isomorphic G → f (Quot.mk _ G) = 0 := by
  refine ⟨fun hf => ⟨hom_apply_self k P Q F f hf,
    fun G h => hom_apply_of_not_isomorphic k P Q F G h f hf⟩, fun h => ?_⟩
  refine Finsupp.ext fun a => ?_
  obtain ⟨G, rfl⟩ := Quot.exists_rep a
  by_cases hG : F.Isomorphic G
  · rw [← Quot.sound hG, h.1]
    exact (hom_apply_self k P Q F _ rfl).symm
  · rw [h.2 G hG]
    exact (hom_apply_of_not_isomorphic k P Q F G hG _ rfl).symm

/-- The linear combination `∑ λ F` of diagrams of the source: every morphism is the sum, over
the classes of diagrams with a non-zero coefficient in it, of that coefficient times the
morphism of a diagram of the class. -/
theorem eq_sum_apply_smul_hom (P Q : RibbonCat k C) (f : RibbonCat.Hom k P Q) :
    (f : P ⟶ Q) = ∑ a ∈ f.support, f a • (Quot.out a : Diagram P Q).hom k := by
  have key : ∀ (A B : Boundary C) (g : RibbonCat.Hom k A B),
      g = ∑ a ∈ g.support, g a • (Quot.out a : Diagram A B).toHom k := by
    intro A B g
    conv_lhs => rw [← Finsupp.sum_single g]
    refine Finset.sum_congr rfl fun a _ => ?_
    unfold Diagram.toHom
    rw [Quot.out_eq, Finsupp.smul_single, smul_eq_mul, mul_one]
  exact key P Q f

/-- The morphism of a diagram is the linear combination `Diagram.toHom` by which the file of the
category gives the identities and the composites of the category. -/
theorem hom_eq_toHom (P Q : RibbonCat k C) (F : Diagram P Q) : F.hom k = F.toHom k :=
  rfl

/-! ### Identities and composites -/

/-- The identity of an object is the morphism of every diagram of vertical ribbons over it. -/
theorem id_eq_hom (P : RibbonCat k C) (E : Diagram P P) (h : E.IsVertical) : 𝟙 P = E.hom k :=
  CategorySanity.id_eq_toHom k P E h

/-- The identity of every object is the morphism of some diagram of vertical ribbons. -/
theorem exists_id_eq_hom (P : RibbonCat k C) : ∃ E : Diagram P P, E.IsVertical ∧ 𝟙 P = E.hom k :=
  CategorySanity.exists_id_eq_toHom k P

/-- The composite of the morphisms of two diagrams is the morphism of every stack of the first
below the second. -/
theorem hom_comp_hom (P Q R : RibbonCat k C) (F : Diagram P Q) (G : Diagram Q R)
    (H : Diagram P R) (h : F.IsStack G H) : F.hom k ≫ G.hom k = H.hom k :=
  CategorySanity.comp_toHom k P Q R F G H h _ _ rfl rfl

/-- Every two composable diagrams have a stack, and the composite of their morphisms is its
morphism. -/
theorem exists_hom_comp_hom (P Q R : RibbonCat k C) (F : Diagram P Q) (G : Diagram Q R) :
    ∃ H : Diagram P R, F.IsStack G H ∧ F.hom k ≫ G.hom k = H.hom k :=
  CategorySanity.exists_comp_toHom k P Q R F G _ _ rfl rfl

/-- The formula of the source for the composite of two linear combinations of diagrams: the
coefficients are multiplied, and each diagram of the first is stacked below each diagram of the
second. -/
theorem sum_smul_hom_comp (P Q R : RibbonCat k C) {ι κ : Type} (s : Finset ι) (t : Finset κ)
    (l : ι → k) (m : κ → k) (F : ι → Diagram P Q) (G : κ → Diagram Q R)
    (H : ι → κ → Diagram P R) (h : ∀ i j, (F i).IsStack (G j) (H i j)) :
    (∑ i ∈ s, l i • (F i).hom k) ≫ (∑ j ∈ t, m j • (G j).hom k) =
      ∑ i ∈ s, ∑ j ∈ t, (l i * m j) • (H i j).hom k := by
  rw [CategorySanity.comp_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
    rw [hom_comp_hom k P Q R (F i) (G j) (H i j) (h i j)]

/-! ### Linear combinations -/

/-- Over a non-trivial ring of coefficients, two diagrams give the same morphism exactly when
they are isomorphic. -/
theorem hom_eq_hom_iff [Nontrivial k] (P Q : RibbonCat k C) (F G : Diagram P Q) :
    F.hom k = G.hom k ↔ F.Isomorphic G :=
  CategorySanity.toHom_eq_iff k

/-- The morphisms of diagrams, one for each isomorphism class, form a basis of the module of
morphisms between two objects. -/
theorem exists_basis_hom (P Q : RibbonCat k C) :
    ∃ b : Module.Basis (Quot (Diagram.Isomorphic (A := P) (B := Q))) k (P ⟶ Q),
      ∀ F : Diagram P Q, b (Quot.mk _ F) = F.hom k :=
  ⟨Finsupp.basisSingleOne, fun _ => congrFun Finsupp.coe_basisSingleOne _⟩

/-- Every morphism is a finite linear combination of morphisms of diagrams. -/
theorem exists_eq_sum_smul_hom (P Q : RibbonCat k C) (f : P ⟶ Q) :
    ∃ (s : Finset (Diagram P Q)) (l : Diagram P Q → k), f = ∑ F ∈ s, l F • F.hom k := by
  have key : ∀ (A B : Boundary C) (g : RibbonCat.Hom k A B),
      ∃ (s : Finset (Diagram A B)) (l : Diagram A B → k), g = ∑ F ∈ s, l F • F.toHom k := by
    intro A B g
    have hg : g ∈ Submodule.span k (range (Diagram.toHom k (A := A) (B := B))) := by
      rw [CategorySanity.span_range_toHom k]
      exact Submodule.mem_top
    rw [Finsupp.mem_span_range_iff_exists_finsupp] at hg
    obtain ⟨c, rfl⟩ := hg
    exact ⟨c.support, c, rfl⟩
  exact key P Q f

/-! ### Examples -/

/-- The morphism of the vertical ribbon over a point is the identity of the object with that one
point. -/
theorem hom_vertical (p : ℝ × ℝ) (hp : p ∈ openSquare) (v : ℝ × ℝ) (hv : v ≠ 0) (X : C)
    (ε : Bool) :
    (Diagram.vertical p hp v hv X ε).hom k =
      @CategoryStruct.id (RibbonCat k C) _ (Boundary.single p hp v hv X ε) :=
  (CategorySanity.id_single k p hp v hv X ε).symm

/-- The morphism of the empty diagram is the identity of an object without points. Over a
non-trivial ring of coefficients the morphism of a single coupon, coloured by an endomorphism of
the unit object, is another morphism. -/
theorem hom_void (P : RibbonCat k C) [Nontrivial k] (hP : Boundary.pts P = ∅)
    (f : 𝟙_ C ⟶ 𝟙_ C) :
    (Diagram.void hP hP).hom k = 𝟙 P ∧ (Diagram.floating hP hP f).hom k ≠ 𝟙 P :=
  ⟨(CategorySanity.id_empty k P hP f).1.symm, fun h => (CategorySanity.id_empty k P hP f).2 h.symm⟩

/-! ### The colours of coupons -/

/-- Over a non-trivial ring of coefficients the coupon between two upward ribbons embeds every
set of morphisms of the colours into the morphisms of the category: different colours of the
coupon give different morphisms. -/
theorem hom_elementary_injective [Nontrivial k] (X Y : C) :
    Function.Injective fun f : X ⟶ Y => (Diagram.elementary f).hom k := by
  intro f g h
  have h1 := (IsotopySanity.colours_eq_of_isomorphic ((hom_eq_hom_iff k _ _ _ _).1 h)).2
  have h2 : Arrow.mk f ∈ range fun c => Arrow.mk ((Diagram.elementary f).colouring.coupon c) :=
    ⟨(0 : Fin 1), rfl⟩
  rw [h1] at h2
  obtain ⟨c, hc⟩ := h2
  have h3 : Arrow.mk g = Arrow.mk f := hc
  exact ((Arrow.mk_inj _ _).1 h3).symm

/-- Two composable arrows that are equal, as arrows, to two others have an equal composite. -/
private theorem arrow_mk_comp_eq {D : Type u} [Category.{v} D] {a b c a' b' c' : D}
    {p : a ⟶ b} {q : b ⟶ c} {f : a' ⟶ b'} {g : b' ⟶ c'} (hp : Arrow.mk p = Arrow.mk f)
    (hq : Arrow.mk q = Arrow.mk g) : Arrow.mk (p ≫ q) = Arrow.mk (f ≫ g) := by
  obtain rfl : a = a' := congrArg (fun A : Arrow D => A.left) hp
  obtain rfl : b = b' := congrArg (fun A : Arrow D => A.right) hp
  obtain rfl : c = c' := congrArg (fun A : Arrow D => A.right) hq
  rw [(Arrow.mk_inj _ _).1 hp, (Arrow.mk_inj _ _).1 hq]

/-- Proposition 1.8 of the source on the morphisms of diagrams: for a linear ribbon category `V`
of colours there is a linear functor from the category of ribbon diagrams over the square to
`V` that is full, surjective on objects, and sends the morphism of one coupon between two
upward ribbons to the colour of the coupon. It sends the morphism of the graph of two coupons
joined by a straight ribbon to the composite of their colours, so to the identity when both
coupons are coloured by the identity. -/
theorem exists_full_functor_map_hom (V : Type u) [Category.{v} V] [MonoidalCategory V]
    [BraidedCategory V] [RightRigidCategory V] [Preadditive V] [Linear k V]
    [MonoidalPreadditive V] [MonoidalLinear k V] (θ : 𝟭 V ≅ 𝟭 V) (hθ : TensorCat.IsRibbon θ) :
    ∃ (F : RibbonCat k V ⥤ V) (_ : F.Additive), F.Linear k ∧ F.Full ∧
      Function.Surjective F.obj ∧
      (∀ (X Y : V) (f : X ⟶ Y),
        Arrow.mk (F.map ((Diagram.elementary f).hom k)) = Arrow.mk f) ∧
      ∀ (X Y Z : V) (f : X ⟶ Y) (g : Y ⟶ Z)
        (H : Diagram (Boundary.single (1 / 2, 1 / 2) half_mem_openSquare (1, 0) (by simp) X true)
          (Boundary.single (1 / 2, 1 / 2) half_mem_openSquare (1, 0) (by simp) Z true)),
        (Diagram.elementary f).IsStack (Diagram.elementary g) H →
          Arrow.mk (F.map (H.hom k)) = Arrow.mk (f ≫ g) := by
  obtain ⟨M, Br, Rg, ϑ, -, -, F, -, hA, hL, -, hF, hS, -, hC⟩ :=
    (isCentredEvaluation_presentedVal hθ).exists_full_ribbon_functor k hθ
  suffices he : ∀ (X Y : V) (f : X ⟶ Y),
      Arrow.mk (F.map ((Diagram.elementary f).hom k)) = Arrow.mk f by
    refine ⟨F, hA, hL, hF, hS, he, fun X Y Z f g H hH => ?_⟩
    rw [← hom_comp_hom k _ _ _ _ _ H hH]
    exact (congrArg Arrow.mk (F.map_comp _ _)).trans (arrow_mk_comp_eq (he X Y f) (he Y Z g))
  refine fun X Y f => hC _ _ (Diagram.elementary f) (0 : Fin 1) (0 : Fin 2)
    (1 : Fin 2) rfl rfl rfl rfl rfl rfl ?_ ?_ ⟨1 / 2, ?_, fun q _ => ?_⟩
  · show (Diagram.legStrand 0 0).2.2 = 0
    rw [Diagram.legStrand_zero_apply]
    simp
  · show (Diagram.legStrand 1 1).2.2 = 1
    rw [Diagram.legStrand_one_apply]
    norm_num
  · intro ρ s _
    refine ⟨?_, rfl⟩
    show (Diagram.legStrand ρ s).1 = 1 / 2
    fin_cases ρ
    · exact congrArg Prod.fst (Diagram.legStrand_zero_apply s)
    · exact congrArg Prod.fst (Diagram.legStrand_one_apply s)
  · show (Diagram.midPlaque q).1 = 1 / 2
    rw [Diagram.midPlaque_apply]

/-- The graph of two coupons coloured by identities and joined by a straight ribbon is not the
identity of the category of diagrams: over a non-trivial ring of coefficients the identity is
taken only by the evaluation. -/
theorem hom_two_identity_coupons_ne_id [Nontrivial k] (X : C)
    (H : Diagram (Boundary.single (1 / 2, 1 / 2) half_mem_openSquare (1, 0) (by simp) X true)
      (Boundary.single (1 / 2, 1 / 2) half_mem_openSquare (1, 0) (by simp) X true))
    (h : (Diagram.elementary (𝟙 X)).IsStack (Diagram.elementary (𝟙 X)) H) :
    H.hom k ≠ @CategoryStruct.id (RibbonCat k C) _
      (Boundary.single (1 / 2, 1 / 2) half_mem_openSquare (1, 0) (by simp) X true) := by
  intro he
  rw [← hom_vertical k _ half_mem_openSquare (1, 0) (by simp) X true] at he
  have h1 := ((hom_eq_hom_iff k _ _ _ _).1 he).coupons_eq
  have h3 : H.graph.coupons = 0 := h1
  have h4 : H.figure.2.Nonempty := by
    rw [h.2]
    exact ⟨_, Or.inl ⟨_, ⟨(0 : Fin 1), rfl⟩, rfl⟩⟩
  obtain ⟨w, c, -⟩ := h4
  rw [h3] at c
  exact c.elim0

/-! ### Framings and directions -/

/-- Over a non-trivial ring of coefficients the morphism remembers the framing: the ribbon
twisted by a full turn and the vertical ribbon with constant framing give different
morphisms. -/
theorem hom_fullTwist_ne_hom_vertical [Nontrivial k] (X : C) (ε : Bool) :
    (Diagram.fullTwist X ε).hom k ≠
      (Diagram.vertical (1 / 2, 1 / 2) half_mem_openSquare (1, 0) (by simp) X ε).hom k :=
  fun h => IsotopySanity.not_isomorphic_fullTwist_vertical X ε ((hom_eq_hom_iff k _ _ _ _).1 h)

/-- Over a non-trivial ring of coefficients the morphism remembers the directions of the ribbons
inside the cube: two coupons joined by a ribbon and the same coupons joined by the reversed
ribbon give different morphisms. -/
theorem hom_dumbbell_ne_hom_reverse [Nontrivial k] (P Q : RibbonCat k C)
    (hP : Boundary.pts P = ∅) (hQ : Boundary.pts Q = ∅)
    (col : (dumbbellGraph true).Colouring C) (col' : (dumbbellGraph false).Colouring C) :
    (Diagram.dumbbell hP hQ true col).hom k ≠ (Diagram.dumbbell hP hQ false col').hom k :=
  fun h => IsotopySanity.not_isomorphic_dumbbell_reverse hP hQ col col'
    ((hom_eq_hom_iff k P Q _ _).1 h)

/-! ### The ribbon structure -/

/-- Remark 1.7 and Figure 3 of the source: the category of ribbon diagrams over the square has
a monoidal structure of juxtaposition, with the braiding of crossing ribbons and the twist of
twisted ribbons, which is a ribbon structure. In it the tensor product of the morphisms of two
diagrams is the morphism of a juxtaposition of them, the braiding of two objects is the
morphism of the diagram in which the ribbons over the first cross in front of those over the
second, and the twist of an object is the morphism of the diagram in which the ribbons over it
make one full turn. -/
theorem exists_tensor_braiding_twist_hom :
    ∃ (M : MonoidalCategory (RibbonCat k C)) (Br : BraidedCategory (RibbonCat k C))
      (Rg : RightRigidCategory (RibbonCat k C)) (ϑ : 𝟭 (RibbonCat k C) ≅ 𝟭 (RibbonCat k C)),
      RibbonCat.IsCrossingTwist M Br Rg ϑ ∧ TensorCat.IsRibbon ϑ ∧
      (∀ {A B A' B' : Boundary C} (F : Diagram A B) (G : Diagram A' B'),
        ∃ H : Diagram (A.tensor A') (B.tensor B'), F.IsTensor G H ∧
          Arrow.mk (F.hom k ⊗ₘ G.hom k) = Arrow.mk (H.hom k)) ∧
      (∀ A B : RibbonCat k C, ∃ E : Diagram (Boundary.tensor A B) (Boundary.tensor B A),
        E.figure = Boundary.braidFigure A B ∧ Arrow.mk (β_ A B).hom = Arrow.mk (E.hom k)) ∧
      ∀ A : RibbonCat k C, ∃ E : Diagram A A, E.figure = Boundary.tubeFigure A Block.fullTurn ∧
        Arrow.mk (ϑ.hom.app A) = Arrow.mk (E.hom k) := by
  obtain ⟨M, Br, Rg, ϑ, h, hr, -⟩ := CategorySanity.exists_isCrossingTwist_isRibbon k (C := C)
  exact ⟨M, Br, Rg, ϑ, h, hr, h.1.2.2.2.2.2.2.1, h.2.1, h.2.2.1⟩

/-- Remark 1.7 of the source, the duals: in that ribbon structure the points of the dual of an
object are its points with the opposite directions. The unit of the duality is the morphism of
the diagram of caps, arcs with both ends on the top face that join each point of the object to
the same point of its dual, and the counit is the morphism of the diagram of cups, arcs with
both ends on the bottom face. -/
theorem exists_dual_cap_cup_hom :
    ∃ (M : MonoidalCategory (RibbonCat k C)) (Br : BraidedCategory (RibbonCat k C))
      (Rg : RightRigidCategory (RibbonCat k C)) (ϑ : 𝟭 (RibbonCat k C) ≅ 𝟭 (RibbonCat k C)),
      RibbonCat.IsCrossingTwist M Br Rg ϑ ∧ TensorCat.IsRibbon ϑ ∧
      (∀ (A : RibbonCat k C) (p v : ℝ × ℝ) (X : C) (ε : Bool),
        (p, v, X, ε) ∈ Boundary.pts (Aᘁ : RibbonCat k C) ↔ (p, v, X, !ε) ∈ Boundary.pts A) ∧
      (∀ (P : RibbonCat k C) (c : ℝ), Boundary.IsPush P c →
        ∃ E : Diagram Boundary.empty (Boundary.tensor P (Boundary.dual P)),
          E.figure = Boundary.arcsFigure true c P ∧ Arrow.mk (η_ P Pᘁ) = Arrow.mk (E.hom k)) ∧
      ∀ (P : RibbonCat k C) (c : ℝ), Boundary.IsPush P c →
        ∃ E : Diagram (Boundary.tensor (Boundary.dual P) P) Boundary.empty,
          E.figure = Boundary.arcsFigure false c P ∧ Arrow.mk (ε_ P Pᘁ) = Arrow.mk (E.hom k) := by
  obtain ⟨M, Br, Rg, ϑ, h, hr, -, -, hd⟩ :=
    CategorySanity.exists_isCrossingTwist_isRibbon k (C := C)
  exact ⟨M, Br, Rg, ϑ, h, hr, hd, h.2.2.2.2.1, h.2.2.2.2.2⟩

/-! ### Crossings -/

/-- Crossings: when the double braiding of the colours of two upward points is not the identity in
the linear ribbon category of colours, the composite of the morphisms of the two diagrams of
crossing ribbons over these points is not the identity. -/
theorem hom_crossing_comp_hom_crossing_ne_id [Nontrivial k] {V : Type u} [Category.{v} V]
    [MonoidalCategory V] [BraidedCategory V] [RightRigidCategory V] [Preadditive V] [Linear k V]
    [MonoidalPreadditive V] [MonoidalLinear k V] (θ : 𝟭 V ≅ 𝟭 V) (hθ : TensorCat.IsRibbon θ)
    {A B : Boundary V} {a b : (ℝ × ℝ) × (ℝ × ℝ) × V × Bool} (hA : A.pts = {a})
    (ha : a.2.2.2 = true) (hB : B.pts = {b}) (hb : b.2.2.2 = true)
    (hne : (β_ a.2.2.1 b.2.2.1).hom ≫ (β_ b.2.2.1 a.2.2.1).hom ≠ 𝟙 (a.2.2.1 ⊗ b.2.2.1))
    {E₁ : Diagram (A.tensor B) (B.tensor A)} {E₂ : Diagram (B.tensor A) (A.tensor B)}
    (h₁ : E₁.figure = Boundary.braidFigure A B) (h₂ : E₂.figure = Boundary.braidFigure B A) :
    @CategoryStruct.comp (RibbonCat k V) _ _ _ _ (E₁.hom k) (E₂.hom k) ≠
      @CategoryStruct.id (RibbonCat k V) _ (A.tensor B) := by
  obtain ⟨S, hS⟩ := E₁.exists_isStack E₂
  obtain ⟨E, hE⟩ := (A.tensor B).exists_isVertical
  rw [hom_comp_hom k _ _ _ E₁ E₂ S hS, id_eq_hom k _ E hE]
  exact fun h => IsotopySanity.not_isomorphic_doubleCrossing k θ hθ hA ha hB hb hne h₁ h₂ hS hE
    ((hom_eq_hom_iff k _ _ S E).1 h)

/-! ### Surfaces -/

/-- The square among the surfaces: the equivalence of the category of ribbon diagrams over the
square with the linear combinations of isotopy classes of ribbon diagrams over the open square of
the plane, an oriented surface, sends the morphism of a diagram to the class of the same diagram
read over that surface. -/
theorem surfaceFunctor_map_hom (P Q : RibbonCat k C) (F : Diagram P Q) :
    (RibbonCat.surfaceFunctor k C).IsEquivalence ∧
      (RibbonCat.surfaceFunctor k C).map (F.hom k) =
        (Free.embedding k _).map (StackSystem.homMk (Diagram.toSurface F)) :=
  ⟨inferInstance, CategorySanity.surfaceFunctor_map_toHom k P Q F _ rfl⟩

/-- Remark 1.6 of the source, for the square: the functor induced by the inclusion of the open
square into a larger open subset `V` of the plane sends the morphism of a diagram over the
square to the isotopy class of the same diagram read over `V`, which draws the same figure. -/
theorem inclusion_map_hom (V : TopologicalSpace.Opens (ℝ × ℝ)) (h : openSquareOpens ≤ V)
    (P Q : RibbonCat k C) (F : Diagram P Q) :
    (RibbonCat.surfaceFunctor k C ⋙ freeFunctor k (isotopyInclusion h C)).map (F.hom k) =
        (Free.embedding k _).map
          (StackSystem.homMk (S := isotopySystem V C) ((Diagram.toSurface F).inclusion h)) ∧
      ((Diagram.toSurface F).inclusion h).figure = (Diagram.toSurface F).figure :=
  ⟨(CategorySanity.surfaceFunctor_inclusion k V h P Q F 0 (F.hom k) 0 rfl).2.2.1, rfl⟩

/-- Definition 1.9 of the source, for the square: for a ribbon category of colours, the functor from
the category of ribbon diagrams over the square onto the skein category of the open square of the
plane sends the morphism of a diagram to the morphism of the skein category that the diagram
gives. -/
theorem ofSquare_map_hom [BraidedCategory C] [Preadditive C] [Linear k C]
    [MonoidalPreadditive C] [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C} (hθ : TensorCat.IsRibbon θ)
    (P Q : RibbonCat k C) (F : Diagram P Q) :
    (SkeinCat.ofSquare k hθ).map (F.hom k) = SkeinCat.homMk k θ (Diagram.toSurface F) :=
  SkeinCat.ofSquare_map_toHom k hθ F

/-! ### What is not the morphism of a diagram -/

/-- Over a non-trivial ring of coefficients the morphism of a diagram is not zero. -/
theorem hom_ne_zero [Nontrivial k] (P Q : RibbonCat k C) (F : Diagram P Q) : F.hom k ≠ 0 :=
  CategorySanity.toHom_ne_zero k F

/-- Over a non-trivial ring of coefficients the sum of the morphisms of two diagrams is not the
morphism of a diagram. -/
theorem hom_add_hom_ne_hom [Nontrivial k] (P Q : RibbonCat k C) (F G H : Diagram P Q) :
    F.hom k + G.hom k ≠ H.hom k := by
  intro h
  have h' : (Finsupp.single (Quot.mk _ F) (1 : k) + Finsupp.single (Quot.mk _ G) 1 :
      RibbonCat.Hom k P Q) = Finsupp.single (Quot.mk _ H) 1 := h
  have h1 := congrArg (Finsupp.linearCombination k fun _ => (1 : k)) h'
  simp at h1

end HomSanity

end RibbonGraphB
