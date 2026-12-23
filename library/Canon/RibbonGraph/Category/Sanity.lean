import Canon.RibbonGraph.Category
import Canon.RibbonGraph.Category.Witnesses.Surface
import Canon.RibbonGraph.Isotopy.Sanity
import Canon.RibbonGraph.Stack.Sanity
import Canon.Lemmas.RibbonGraph.RibbonLaw
import Canon.Lemmas.RibbonGraph.Surface.IsotopyInclusion

/-!
# Tests for the category of coloured ribbon diagrams over the square

* Objects and morphisms: the objects are the boundaries, the morphisms are the linear
  combinations of classes of diagrams, the classes of diagrams span them, two diagrams give the
  same morphism exactly when they are isomorphic, and a coupon pushed aside gives the same
  morphism.
* Identities: the identity of a boundary is the morphism of every diagram of vertical ribbons
  over it; for a boundary with one point this is the vertical ribbon, for a boundary without
  points it is the empty diagram and not a coupon.
* Framing: the ribbon over a point whose framing makes one full turn does not give the identity
  of that point, so a morphism records the framing of the ribbons.
* Composites: the composite of the morphisms of two diagrams is the morphism of every stack of
  the first below the second; a coupon composed with the empty diagram is the coupon in the
  lower or in the upper half of the cube; two coupons of different colours on one ribbon do not
  commute, and their composite has the first coupon below the second; the composition of linear
  combinations is given by the formula of the source, and it is the only bilinear composition
  that stacks diagrams.
* The laws of the category say that stacking is unital and associative up to isomorphism.
* The category is a ribbon category: it is monoidal by juxtaposition, braided by crossings, has
  duals with the opposite directions and a twist by full turns.
* The category over a surface: the category of ribbon diagrams over the square is the case of
  the open square of the plane of the category of ribbon diagrams over a surface. The inclusion
  of an open subset of a surface into a larger one induces a linear functor between their
  categories of ribbon diagrams, which reads each diagram over the larger subset; so does the
  inclusion of the open square into a larger open subset of the plane.
-/

namespace RibbonGraphB

namespace CategorySanity

open CategoryTheory MonoidalCategory Set
open scoped Manifold _root_.ContDiff

universe w v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

variable (k : Type w) [CommRing k]

/-! ### Objects and morphisms -/

/-- The objects of the category are the boundaries, and the morphisms between two of them are
the finitely supported functions from the isomorphism classes of diagrams to the ring of
coefficients. -/
theorem hom_eq (P Q : RibbonCat k C) :
    (RibbonCat k C : Type _) = Boundary C ∧
      (P ⟶ Q) = (Quot (Diagram.Isomorphic (A := P) (B := Q)) →₀ k) :=
  ⟨rfl, rfl⟩

variable {A B D : Boundary C}

/-- Isomorphic diagrams give the same morphism. -/
theorem toHom_eq_of_isomorphic {F G : Diagram A B} (h : F.Isomorphic G) :
    F.toHom k = G.toHom k := by
  unfold Diagram.toHom
  rw [Quot.sound h]

/-- A coupon pushed towards the viewer gives the same morphism: a morphism records a diagram
up to isotopy, not the place of its coupons. -/
theorem toHom_floating_eq_toHom_floatingAt (hA : A.pts = ∅) (hB : B.pts = ∅) (f : 𝟙_ C ⟶ 𝟙_ C)
    (ho : ((1 / 2 + 1 / 10, 1 / 4, 1 / 3) : ℝ × ℝ × ℝ) ∈ openCube)
    (ho' : ((1 / 2 + 1 / 10, 1 / 4 + 1 / 2, 1 / 3 + 1 / 3) : ℝ × ℝ × ℝ) ∈ openCube) :
    (Diagram.floating hA hB f : Diagram A B).toHom k =
      (Diagram.floatingAt hA hB (1 / 2 + 1 / 10, 1 / 4, 1 / 3) ho ho' f).toHom k :=
  toHom_eq_of_isomorphic k (IsotopySanity.isomorphic_of_isotopic
    (IsotopySanity.isotopic_floating_floatingAt hA hB f (1 / 10) ⟨by norm_num, le_rfl⟩ ho ho'))

/-- Over a non-trivial ring of coefficients, two diagrams give the same morphism only if they
are isomorphic. -/
theorem toHom_eq_iff [Nontrivial k] {F G : Diagram A B} :
    F.toHom k = G.toHom k ↔ F.Isomorphic G := by
  refine ⟨fun h => ?_, toHom_eq_of_isomorphic k⟩
  have h1 : Quot.mk Diagram.Isomorphic F = Quot.mk Diagram.Isomorphic G :=
    Finsupp.single_left_injective (one_ne_zero (α := k)) h
  have h2 : Relation.EqvGen Diagram.Isomorphic F G := Quot.eqvGen_exact h1
  exact (Equivalence.eqvGen_iff (Relation.EqvGen.is_equivalence Diagram.IsotopicB)).1 h2

/-- Over a non-trivial ring of coefficients the empty diagram and a coupon give different
morphisms between two boundaries without points. -/
theorem toHom_void_ne_toHom_floating [Nontrivial k] (hA : A.pts = ∅) (hB : B.pts = ∅)
    (f : 𝟙_ C ⟶ 𝟙_ C) :
    (Diagram.void hA hB).toHom k ≠ (Diagram.floating hA hB f).toHom k := fun h =>
  IsotopySanity.not_isomorphic_void_floating hA hB f ((toHom_eq_iff k).1 h)

/-- Every morphism is a linear combination of the morphisms given by diagrams. -/
theorem span_range_toHom :
    Submodule.span k (range (Diagram.toHom k (A := A) (B := B))) = ⊤ := by
  rw [eq_top_iff]
  rintro f -
  induction f using Finsupp.induction_linear with
  | zero => exact Submodule.zero_mem _
  | add f g hf hg => exact Submodule.add_mem _ hf hg
  | single q c =>
    obtain ⟨F, rfl⟩ := Quot.exists_rep q
    have e : (Finsupp.single (Quot.mk Diagram.Isomorphic F) c :
        RibbonCat.Hom k A B) = c • F.toHom k := by
      simp [Diagram.toHom]
    rw [e]
    exact Submodule.smul_mem _ c (Submodule.subset_span ⟨F, rfl⟩)

/-- Over a non-trivial ring of coefficients the morphism given by a diagram is not zero. -/
theorem toHom_ne_zero [Nontrivial k] (F : Diagram A B) : F.toHom k ≠ 0 := by
  unfold Diagram.toHom
  exact Finsupp.single_ne_zero.2 one_ne_zero

/-- The coefficient of the morphism of a diagram at the class of that diagram is `1`. -/
theorem toHom_apply_self (F : Diagram A B) :
    (F.toHom k) (Quot.mk Diagram.Isomorphic F) = 1 := by
  simp [Diagram.toHom]

/-! ### Identities -/

/-- The identity of a boundary is the morphism of every diagram of vertical ribbons over it. -/
theorem id_eq_toHom (P : RibbonCat k C) (E : Diagram P P) (h : E.IsVertical) :
    𝟙 P = E.toHom k :=
  RibbonCat.idHom_eq k h

/-- The identity of every boundary is the morphism of a diagram of vertical ribbons. -/
theorem exists_id_eq_toHom (P : RibbonCat k C) :
    ∃ E : Diagram P P, E.IsVertical ∧ 𝟙 P = E.toHom k := by
  obtain ⟨E, hE⟩ := Boundary.exists_isVertical P
  exact ⟨E, hE, id_eq_toHom k P E hE⟩

/-- The identity of the boundary with one point is the morphism of the vertical ribbon over
that point. -/
theorem id_single (p : ℝ × ℝ) (hp : p ∈ openSquare) (v : ℝ × ℝ) (hv : v ≠ 0) (X : C)
    (ε : Bool) :
    @CategoryStruct.id (RibbonCat k C) _ (Boundary.single p hp v hv X ε) =
      (Diagram.vertical p hp v hv X ε).toHom k :=
  id_eq_toHom k _ _ (StackSanity.isVertical_vertical p hp v hv X ε)

/-- The identity of a boundary without points is the morphism of the empty diagram; over a
non-trivial ring of coefficients it is not the morphism of a coupon. -/
theorem id_empty [Nontrivial k] (P : RibbonCat k C) (hP : Boundary.pts P = ∅)
    (f : 𝟙_ C ⟶ 𝟙_ C) :
    𝟙 P = (Diagram.void hP hP).toHom k ∧ 𝟙 P ≠ (Diagram.floating hP hP f).toHom k := by
  have h1 := id_eq_toHom k P _ (StackSanity.isVertical_void hP)
  refine ⟨h1, ?_⟩
  rw [h1]
  exact toHom_void_ne_toHom_floating k hP hP f

/-- Framing. Over a non-trivial ring of coefficients the identity of the boundary with one point
at the centre of the square is not the morphism of the ribbon over that point whose framing makes
one full turn, although this ribbon has the points, the tangent vectors and the colour of the
vertical ribbon: a morphism records the framing of the ribbons. -/
theorem id_single_ne_toHom_fullTwist [Nontrivial k] (X : C) (ε : Bool) :
    @CategoryStruct.id (RibbonCat k C) _
        (Boundary.single (1 / 2, 1 / 2) half_mem_openSquare (1, 0) (by simp) X ε) ≠
      (Diagram.fullTwist X ε).toHom k := by
  rw [id_single]
  exact fun h => IsotopySanity.not_isomorphic_fullTwist_vertical X ε ((toHom_eq_iff k).1 h.symm)

/-! ### Composites -/

/-- The composite of the morphisms of two diagrams is the morphism of every stack of the first
below the second. -/
theorem comp_toHom (P Q R : RibbonCat k C) (F : Diagram P Q) (G : Diagram Q R)
    (H : Diagram P R) (h : F.IsStack G H) (f : P ⟶ Q) (g : Q ⟶ R) (hf : f = F.toHom k)
    (hg : g = G.toHom k) : f ≫ g = H.toHom k := by
  subst hf hg
  exact RibbonCat.stackHom_toHom k h

/-- Every two composable diagrams have a stack, and the composite of their morphisms is its
morphism. -/
theorem exists_comp_toHom (P Q R : RibbonCat k C) (F : Diagram P Q) (G : Diagram Q R)
    (f : P ⟶ Q) (g : Q ⟶ R) (hf : f = F.toHom k) (hg : g = G.toHom k) :
    ∃ H : Diagram P R, F.IsStack G H ∧ f ≫ g = H.toHom k := by
  obtain ⟨H, hH⟩ := F.exists_isStack G
  exact ⟨H, hH, comp_toHom k P Q R F G H hH f g hf hg⟩

/-- The diagram without ribbons of one coupon, coloured by `f`, between the heights `z` and
`z + h`. -/
noncomputable def couponAt (hA : A.pts = ∅) (hB : B.pts = ∅) (z h : ℝ) (hz : 0 < z ∧ 0 < h ∧ z + h < 1)
    (f : 𝟙_ C ⟶ 𝟙_ C) : Diagram A B :=
  Diagram.floatingRect hA hB (1 / 2, 1 / 4, z) (1 / 2) h (by norm_num) hz.2.1
    ⟨by norm_num [openSquare], hz.1, by linarith [hz.2.1, hz.2.2]⟩
    ⟨by norm_num [openSquare], add_pos hz.1 hz.2.1, hz.2.2⟩ f

/-- A coupon followed by the empty diagram is the coupon in the lower half of the cube, and the
empty diagram followed by a coupon is the coupon in the upper half: in a composite the first
morphism lies below the second. -/
theorem comp_floatingRect_void (P Q R : RibbonCat k C) (hP : Boundary.pts P = ∅)
    (hQ : Boundary.pts Q = ∅) (hR : Boundary.pts R = ∅) (f : 𝟙_ C ⟶ 𝟙_ C)
    (a : P ⟶ Q) (b : Q ⟶ R) (a' : P ⟶ Q) (b' : Q ⟶ R)
    (ha : a = (couponAt hP hQ (1 / 3) (1 / 3) (by norm_num) f).toHom k)
    (hb : b = (Diagram.void hQ hR).toHom k) (ha' : a' = (Diagram.void hP hQ).toHom k)
    (hb' : b' = (couponAt hQ hR (1 / 3) (1 / 3) (by norm_num) f).toHom k) :
    a ≫ b = (couponAt hP hR (1 / 3 / 2) (1 / 3 / 2) (by norm_num) f).toHom k ∧
      a' ≫ b' = (couponAt hP hR ((1 + 1 / 3) / 2) (1 / 3 / 2) (by norm_num) f).toHom k := by
  subst ha hb ha' hb'
  exact ⟨RibbonCat.stackHom_toHom k (StackSanity.isStack_floatingRect_void hP hQ hR _ _ _ _ _ _ _
      f _ _),
    RibbonCat.stackHom_toHom k (StackSanity.isStack_void_floatingRect hP hQ hR _ _ _ _ _ _ _
      f _ _)⟩

/-- The empty diagram composed with itself is the empty diagram; over a non-trivial ring of
coefficients the composite is not the morphism of a coupon. -/
theorem comp_void [Nontrivial k] (P : RibbonCat k C) (hP : Boundary.pts P = ∅)
    (f : 𝟙_ C ⟶ 𝟙_ C) (a : P ⟶ P) (ha : a = (Diagram.void hP hP).toHom k) :
    a ≫ a = (Diagram.void hP hP).toHom k ∧ a ≫ a ≠ (Diagram.floating hP hP f).toHom k := by
  have h1 : (Diagram.void hP hP : Diagram P P).IsStack (Diagram.void hP hP)
      (Diagram.void hP hP) :=
    StackSanity.isStack_of_isVertical (StackSanity.isVertical_void hP)
  have h2 := comp_toHom k P P P _ _ _ h1 a a ha ha
  refine ⟨h2, ?_⟩
  rw [h2]
  exact toHom_void_ne_toHom_floating k hP hP f

/-- The order of a composite. For two different endomorphisms `f` and `g` of an object, over a
non-trivial ring of coefficients, the composite of the diagram of `f` with the diagram of `g`
is the morphism of every stack of the first below the second, it is not the morphism of a stack
of the second below the first, and the two diagrams do not commute. -/
theorem comp_elementary [Nontrivial k] {X : C} (f g : X ⟶ X) (hfg : f ≠ g)
    (H H' : Diagram (Boundary.single (1 / 2, 1 / 2) half_mem_openSquare (1, 0) (by simp) X true)
      (Boundary.single (1 / 2, 1 / 2) half_mem_openSquare (1, 0) (by simp) X true))
    (h : (Diagram.elementary f).IsStack (Diagram.elementary g) H)
    (h' : (Diagram.elementary g).IsStack (Diagram.elementary f) H')
    (a b : @Quiver.Hom (RibbonCat k C) _
      (Boundary.single (1 / 2, 1 / 2) half_mem_openSquare (1, 0) (by simp) X true)
      (Boundary.single (1 / 2, 1 / 2) half_mem_openSquare (1, 0) (by simp) X true))
    (ha : a = (Diagram.elementary f).toHom k) (hb : b = (Diagram.elementary g).toHom k) :
    a ≫ b = H.toHom k ∧ a ≫ b ≠ H'.toHom k ∧ a ≫ b ≠ b ≫ a := by
  subst ha hb
  have e := RibbonCat.stackHom_toHom k h
  have e' := RibbonCat.stackHom_toHom k h'
  have hne : H.toHom k ≠ H'.toHom k := fun he =>
    StackSanity.not_isomorphic_of_isStack_elementary f g hfg H H' h h' ((toHom_eq_iff k).1 he)
  exact ⟨e, fun he => hne (e.symm.trans he), fun he => hne (e.symm.trans (he.trans e'))⟩

/-- The composition is bilinear. -/
theorem comp_bilinear (P Q R : RibbonCat k C) (f f' : P ⟶ Q) (g g' : Q ⟶ R) (r : k) :
    (f + f') ≫ g = f ≫ g + f' ≫ g ∧ f ≫ (g + g') = f ≫ g + f ≫ g' ∧
      (r • f) ≫ g = r • (f ≫ g) ∧ f ≫ (r • g) = r • (f ≫ g) :=
  ⟨Preadditive.add_comp _ _ _ _ _ _, Preadditive.comp_add _ _ _ _ _ _,
    Linear.smul_comp _ _ _ _ _ _, Linear.comp_smul _ _ _ _ _ _⟩

/-- The formula of the source for the composite of two linear combinations of diagrams: the
coefficients are multiplied and the diagrams are composed pairwise. -/
theorem comp_sum (P Q R : RibbonCat k C) {ι κ : Type} (s : Finset ι) (t : Finset κ)
    (l : ι → k) (m : κ → k) (F : ι → (P ⟶ Q)) (G : κ → (Q ⟶ R)) :
    (∑ i ∈ s, l i • F i) ≫ (∑ j ∈ t, m j • G j) =
      ∑ i ∈ s, ∑ j ∈ t, (l i * m j) • (F i ≫ G j) := by
  rw [Preadditive.sum_comp]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Preadditive.comp_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Linear.smul_comp, Linear.comp_smul, smul_smul]

/-- Stacking, extended bilinearly, is the only bilinear map under which the morphisms of two
diagrams go to the morphism of a stack of them. -/
theorem stackHom_eq_of_bilinear
    (c : RibbonCat.Hom k A B →ₗ[k] RibbonCat.Hom k B D →ₗ[k] RibbonCat.Hom k A D)
    (hc : ∀ (F : Diagram A B) (G : Diagram B D) (H : Diagram A D), F.IsStack G H →
      c (F.toHom k) (G.toHom k) = H.toHom k) : RibbonCat.stackHom k = c := by
  refine LinearMap.ext fun f => LinearMap.ext fun g => ?_
  induction f using Finsupp.induction_linear with
  | zero => simp
  | add f f' hf hf' => rw [map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, hf, hf']
  | single q x =>
    induction g using Finsupp.induction_linear with
    | zero => simp
    | add g g' hg hg' => rw [map_add, map_add, hg, hg']
    | single q' y =>
      obtain ⟨F, rfl⟩ := Quot.exists_rep q
      obtain ⟨G, rfl⟩ := Quot.exists_rep q'
      obtain ⟨H, hH⟩ := F.exists_isStack G
      have e : (Finsupp.single (Quot.mk Diagram.Isomorphic F) x : RibbonCat.Hom k A B) =
          x • F.toHom k := by
        simp [Diagram.toHom]
      have e' : (Finsupp.single (Quot.mk Diagram.Isomorphic G) y : RibbonCat.Hom k B D) =
          y • G.toHom k := by
        simp [Diagram.toHom]
      rw [e, e']
      simp only [map_smul, LinearMap.smul_apply]
      rw [RibbonCat.stackHom_toHom k hH, hc F G H hH]

/-- The composition of the category is the only bilinear composition under which the morphisms
of two diagrams compose to the morphism of a stack of them. -/
theorem comp_eq_of_bilinear (P Q R : RibbonCat k C)
    (c : RibbonCat.Hom k P Q →ₗ[k] RibbonCat.Hom k Q R →ₗ[k] RibbonCat.Hom k P R)
    (hc : ∀ (F : Diagram P Q) (G : Diagram Q R) (H : Diagram P R), F.IsStack G H →
      c (F.toHom k) (G.toHom k) = H.toHom k) (f : P ⟶ Q) (g : Q ⟶ R) : f ≫ g = c f g :=
  congrArg (fun b => b f g) (stackHom_eq_of_bilinear k c hc)

/-! ### The laws of the category -/

/-- The unit laws of the category, read on diagrams over a non-trivial ring of coefficients:
stacking a diagram with a diagram of vertical ribbons, below or above, gives an isomorphic
diagram. -/
theorem isomorphic_of_isStack_isVertical [Nontrivial k] (P Q : RibbonCat k C) (F : Diagram P Q)
    (E : Diagram P P) (E' : Diagram Q Q) (hE : E.IsVertical) (hE' : E'.IsVertical)
    (H H' : Diagram P Q) (h : E.IsStack F H) (h' : F.IsStack E' H') :
    H.Isomorphic F ∧ H'.Isomorphic F := by
  have h1 : 𝟙 P ≫ (F.toHom k : P ⟶ Q) = F.toHom k := Category.id_comp _
  have h2 : (F.toHom k : P ⟶ Q) ≫ 𝟙 Q = F.toHom k := Category.comp_id _
  rw [id_eq_toHom k P E hE, comp_toHom k P P Q E F H h _ _ rfl rfl] at h1
  rw [id_eq_toHom k Q E' hE', comp_toHom k P Q Q F E' H' h' _ _ rfl rfl] at h2
  exact ⟨(toHom_eq_iff k).1 h1, (toHom_eq_iff k).1 h2⟩

/-- The associativity of the category, read on diagrams over a non-trivial ring of
coefficients: the two ways of stacking three diagrams give isomorphic diagrams. -/
theorem isomorphic_of_isStack_assoc [Nontrivial k] (P Q R S : RibbonCat k C) (F : Diagram P Q)
    (G : Diagram Q R) (K : Diagram R S) (FG : Diagram P R) (GK : Diagram Q S)
    (H H' : Diagram P S) (h1 : F.IsStack G FG) (h2 : G.IsStack K GK) (h3 : FG.IsStack K H)
    (h4 : F.IsStack GK H') : H.Isomorphic H' := by
  have e := Category.assoc (show P ⟶ Q from F.toHom k) (show Q ⟶ R from G.toHom k)
    (show R ⟶ S from K.toHom k)
  rw [comp_toHom k P Q R F G FG h1 _ _ rfl rfl, comp_toHom k P R S FG K H h3 _ _ rfl rfl,
    comp_toHom k Q R S G K GK h2 _ _ rfl rfl, comp_toHom k P Q S F GK H' h4 _ _ rfl rfl] at e
  exact (toHom_eq_iff k).1 e

/-! ### The ribbon structure -/

variable (C) in
/-- Remark 1.7 and the first half of Proposition 1.8 of the source: the category of coloured
ribbon diagrams over the square is a ribbon category. It has a monoidal structure given by
juxtaposition, with a braiding given by crossings, duals given by reversing directions and a
twist given by full turns, and the twist is a ribbon structure. In it the unit object has no
point, the points of a tensor product are the points `(x, y)` of the first object moved to
`(x, y / 2)` and those of the second moved to `(x, (1 + y) / 2)`, and the points of the dual of
an object are its points with the opposite directions. -/
theorem exists_isCrossingTwist_isRibbon :
    ∃ (M : MonoidalCategory (RibbonCat k C)) (Br : BraidedCategory (RibbonCat k C))
      (Rg : RightRigidCategory (RibbonCat k C)) (ϑ : 𝟭 (RibbonCat k C) ≅ 𝟭 (RibbonCat k C)),
      RibbonCat.IsCrossingTwist M Br Rg ϑ ∧ TensorCat.IsRibbon ϑ ∧
      Boundary.pts (𝟙_ (RibbonCat k C)) = ∅ ∧
      (∀ (A B : RibbonCat k C) (p v : ℝ × ℝ) (X : C) (ε : Bool),
        (p, v, X, ε) ∈ Boundary.pts (A ⊗ B : RibbonCat k C) ↔
          (∃ q w, (q, w, X, ε) ∈ Boundary.pts A ∧ p = (q.1, q.2 / 2) ∧ v = (w.1, w.2 / 2)) ∨
          ∃ q w, (q, w, X, ε) ∈ Boundary.pts B ∧ p = (q.1, (1 + q.2) / 2) ∧
            v = (w.1, w.2 / 2)) ∧
      ∀ (A : RibbonCat k C) (p v : ℝ × ℝ) (X : C) (ε : Bool),
        (p, v, X, ε) ∈ Boundary.pts (Aᘁ : RibbonCat k C) ↔ (p, v, X, !ε) ∈ Boundary.pts A := by
  have h := RibbonCat.isCrossingTwist k C
  have e : ∀ {a b c d : ℝ}, a = c → b = d → (a, b) = (c, d) := fun h₁ h₂ => by rw [h₁, h₂]
  refine ⟨RibbonCat.monoidalCategory k C, RibbonCat.braidedCategory k C,
    RibbonCat.rightRigidCategory k C, RibbonCat.twistIso k C, h,
    RibbonCat.isRibbon_twistIso k C, ?_, ?_, ?_⟩
  · rw [h.1.2.1]
    rfl
  · intro A B p v X ε
    rw [h.1.1 A B]
    simp only [Boundary.tensor, Boundary.movePt, Block.lHalf, Block.rHalf, Block.app_rect,
      Block.lin_rect, mem_union, mem_image, Prod.mk.injEq, Prod.exists]
    constructor
    · rintro (⟨q1, q2, w1, w2, Y, d, ha, rfl, rfl, rfl, rfl⟩ |
        ⟨q1, q2, w1, w2, Y, d, ha, rfl, rfl, rfl, rfl⟩)
      · exact Or.inl ⟨q1, q2, w1, w2, ha, e (by ring) (by ring), e (by ring) (by ring)⟩
      · exact Or.inr ⟨q1, q2, w1, w2, ha, e (by ring) (by ring), e (by ring) (by ring)⟩
    · rintro (⟨q1, q2, w1, w2, ha, rfl, rfl⟩ | ⟨q1, q2, w1, w2, ha, rfl, rfl⟩)
      · exact Or.inl ⟨q1, q2, w1, w2, X, ε, ha, e (by ring) (by ring), e (by ring) (by ring),
          rfl, rfl⟩
      · exact Or.inr ⟨q1, q2, w1, w2, X, ε, ha, e (by ring) (by ring), e (by ring) (by ring),
          rfl, rfl⟩
  · intro A p v X ε
    rw [h.2.2.2.1 A]
    simp only [Boundary.dual, mem_image, Prod.mk.injEq, Prod.exists]
    constructor
    · rintro ⟨q1, q2, w1, w2, Y, d, ha, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, rfl, rfl⟩
      simpa using ha
    · intro ha
      exact ⟨p.1, p.2, v.1, v.2, X, !ε, ha, by simp⟩

/-! ### The category over a surface -/

/-- The functor from the category of ribbon diagrams over the square to the linear combinations of
isotopy classes of ribbon diagrams over the open square of the plane, the case of the open square of
the category over a surface, sends a boundary to the same boundary read on the plane. -/
theorem surfaceFunctor_obj (P : RibbonCat k C) :
    (RibbonCat.surfaceFunctor k C).obj P = Free.of k (StackSystem.obj (Boundary.toSurface P)) :=
  RibbonCat.surfaceFunctor_obj k P

/-- The functor sends the morphism of a diagram over the square to the morphism of the same
diagram read over the open square of the plane. -/
theorem surfaceFunctor_map_toHom (P Q : RibbonCat k C) (F : Diagram P Q) (f : P ⟶ Q)
    (hf : f = F.toHom k) :
    (RibbonCat.surfaceFunctor k C).map f =
      (Free.embedding k _).map (StackSystem.homMk (Diagram.toSurface F)) := by
  subst hf
  exact RibbonCat.surfaceFunctor_map_toHom k F

/-- The category of ribbon diagrams over the square is the category of ribbon diagrams over the
open square of the plane: the functor between them is bijective on objects and bijective on the
morphisms between every two objects, and so it is an equivalence of categories. -/
theorem surfaceFunctor_bijective :
    Function.Bijective (RibbonCat.surfaceFunctor k C).obj ∧
      (∀ P Q : RibbonCat k C,
        Function.Bijective ((RibbonCat.surfaceFunctor k C).map : (P ⟶ Q) → _)) ∧
      (RibbonCat.surfaceFunctor k C).IsEquivalence :=
  ⟨RibbonCat.surfaceFunctor_obj_bijective k,
    fun P Q => RibbonCat.surfaceFunctor_map_bijective k P Q, inferInstance⟩

/-- The functor to the category over the open square of the plane is linear. -/
theorem surfaceFunctor_map_smul_add (P Q : RibbonCat k C) (r : k) (f g : P ⟶ Q) :
    (RibbonCat.surfaceFunctor k C).map (r • f + g) =
      r • (RibbonCat.surfaceFunctor k C).map f + (RibbonCat.surfaceFunctor k C).map g := by
  rw [Functor.map_add, Functor.map_smul]

/-- In the category of isotopy classes of ribbon diagrams over the open square of the plane, two
diagrams over the square give the same morphism exactly when they are isomorphic, and every morphism
between two boundaries that is given by a composable sequence of diagrams is given by one diagram. -/
theorem surface_homMk_eq_iff {A B : Boundary C} (F F' : Diagram A B) :
    (StackSystem.homMk (S := isotopySystem openSquareOpens C) F.toSurface =
        StackSystem.homMk F'.toSurface ↔ F.Isomorphic F') ∧
      ∀ f : StackSystem.obj (S := isotopySystem openSquareOpens C) A.toSurface ⟶
          StackSystem.obj B.toSurface,
        ∃ T : SurfaceDiagram openSquareOpens A.toSurface B.toSurface, f = StackSystem.homMk T :=
  have h : (isotopySystem openSquareOpens C).Laws := (squareSystem_laws C).of_equiv (squareEquiv C)
  ⟨(StackSystem.homMk_eq_homMk_iff h _ _).trans (Diagram.isomorphic_toSurface_iff F F'),
    fun f => StackSystem.exists_eq_homMk h.exists_isStack h.exists_isUnit f⟩

/-- Over every oriented surface, in the category of ribbon diagrams over an open subset `U` of
it, the diagram of one vertical ribbon over a framed point gives the identity of the object
with that single point, and it is a stack of itself below itself. -/
theorem surface_vertical {M : Type*} [TopologicalSpace M] [ChartedSpace (ℝ × ℝ) M]
    [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M] [IsOrientedAtlas M] (U : TopologicalSpace.Opens M)
    (ξ : TangentBundle 𝓘(ℝ, ℝ × ℝ) M) (hξ : ξ.proj ∈ U) (hv : ξ.snd ≠ 0) (X : C) (ε : Bool) :
    (Free.embedding k (surfaceSystem U C).Presented).map
        (StackSystem.homMk (S := surfaceSystem U C) (SurfaceDiagram.vertical U ξ hξ hv X ε)) =
        𝟙 _ ∧
      (SurfaceDiagram.vertical U ξ hξ hv X ε).IsStack (SurfaceDiagram.vertical U ξ hξ hv X ε)
        (SurfaceDiagram.vertical U ξ hξ hv X ε) := by
  refine ⟨?_, (SurfaceDiagram.isVertical_vertical U ξ hξ hv X ε).isStack⟩
  rw [homMk_vertical]
  exact (Free.embedding k _).map_id _

/-- Remark 1.6 of the source, for inclusions: for open subsets `U ≤ V` of an oriented surface,
the inclusion of `U` into `V` induces a functor from the category of ribbon diagrams over `U`
to the category of ribbon diagrams over `V`. It sends a boundary to the same boundary over `V`
and the morphism of a diagram to the morphism of the same diagram over `V`, and it is
linear. -/
theorem surface_inclusion {M : Type*} [TopologicalSpace M] [ChartedSpace (ℝ × ℝ) M]
    [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M] [IsOrientedAtlas M] {U V : TopologicalSpace.Opens M}
    (h : U ≤ V) {A B : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C} (S : SurfaceDiagram U A B) (r : k)
    (f g : Free.of k (StackSystem.obj (S := surfaceSystem U C) A) ⟶
      Free.of k (StackSystem.obj B)) :
    (SurfaceRibbonCat.inclusion k h C).obj (Free.of k (StackSystem.obj A)) =
        Free.of k (StackSystem.obj (A.inclusion h)) ∧
      (SurfaceRibbonCat.inclusion k h C).map
          ((Free.embedding k _).map (StackSystem.homMk (S := surfaceSystem U C) S)) =
        (Free.embedding k _).map
          (StackSystem.homMk (S := surfaceSystem V C) (S.inclusion h)) ∧
      (SurfaceRibbonCat.inclusion k h C).map (r • f + g) =
        r • (SurfaceRibbonCat.inclusion k h C).map f +
          (SurfaceRibbonCat.inclusion k h C).map g := by
  refine ⟨SurfaceRibbonCat.inclusion_obj k h A, SurfaceRibbonCat.inclusion_map_homMk k h S, ?_⟩
  rw [Functor.map_add, Functor.map_smul]

/-- The functors induced by inclusions compose as the inclusions do, on the morphisms of
diagrams: reading a diagram over `V` and then over `W` is reading it over `W`; and the functor
of the inclusion of `U` into itself keeps the morphism of a diagram. -/
theorem surface_inclusion_comp {M : Type*} [TopologicalSpace M] [ChartedSpace (ℝ × ℝ) M]
    [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M] [IsOrientedAtlas M] {U V W : TopologicalSpace.Opens M}
    (h : U ≤ V) (h' : V ≤ W) {A B : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C}
    (S : SurfaceDiagram U A B) :
    (SurfaceRibbonCat.inclusion k h C ⋙ SurfaceRibbonCat.inclusion k h' C).map
          ((Free.embedding k _).map (StackSystem.homMk (S := surfaceSystem U C) S)) =
        (SurfaceRibbonCat.inclusion k (h.trans h') C).map
          ((Free.embedding k _).map (StackSystem.homMk (S := surfaceSystem U C) S)) ∧
      (SurfaceRibbonCat.inclusion k (le_refl U) C).map
          ((Free.embedding k _).map (StackSystem.homMk (S := surfaceSystem U C) S)) =
        (Free.embedding k _).map (StackSystem.homMk (S := surfaceSystem U C) S) := by
  refine ⟨?_, SurfaceRibbonCat.inclusion_map_homMk k (le_refl U) S⟩
  refine ((congrArg (SurfaceRibbonCat.inclusion k h' C).map
    (SurfaceRibbonCat.inclusion_map_homMk k h S)).trans ?_).trans
    (SurfaceRibbonCat.inclusion_map_homMk k (h.trans h') S).symm
  exact SurfaceRibbonCat.inclusion_map_homMk k h' (S.inclusion h)

/-- Remark 1.6 of the source, for the square: the inclusion of the open square into a larger
open subset `V` of the plane induces a linear functor from the category of ribbon diagrams over
the square to the linear combinations of isotopy classes of ribbon diagrams over `V`. It sends a
boundary to the same boundary read over `V`, with the same points, and the morphism of a diagram
over the square to the class of the same diagram read over `V`, which draws the same figure. -/
theorem surfaceFunctor_inclusion (V : TopologicalSpace.Opens (ℝ × ℝ))
    (h : openSquareOpens ≤ V) (P Q : RibbonCat k C) (F : Diagram P Q) (r : k) (f g : P ⟶ Q)
    (hf : f = F.toHom k) :
    let G := RibbonCat.surfaceFunctor k C ⋙ freeFunctor k (isotopyInclusion h C)
    G.obj P = Free.of k (StackSystem.obj ((Boundary.toSurface P).inclusion h)) ∧
      ((Boundary.toSurface P).inclusion h).pts = (Boundary.toSurface P).pts ∧
      G.map f = (Free.embedding k _).map
        (StackSystem.homMk (S := isotopySystem V C) ((Diagram.toSurface F).inclusion h)) ∧
      ((Diagram.toSurface F).inclusion h).figure = (Diagram.toSurface F).figure ∧
      G.map (r • f + g) = r • G.map f + G.map g := by
  refine ⟨rfl, rfl, ?_, rfl, ?_⟩
  · subst hf
    exact (congrArg (freeFunctor k (isotopyInclusion h C)).map
      (RibbonCat.surfaceFunctor_map_toHom k F)).trans
      (freeFunctor_map_embedding k (isotopyInclusion h C) _)
  · simp only [Functor.comp_map, Functor.map_add, Functor.map_smul]

end CategorySanity

end RibbonGraphB
