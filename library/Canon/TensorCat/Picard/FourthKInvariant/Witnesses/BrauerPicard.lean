/-
The k-invariant of the Brauer–Picard 2-group, and that of the Picard 2-group as its pullback.
-/
import Canon.Lemmas.SharedLemmasB.PicardNerveTruncation
import Canon.Lemmas.DrinfeldCenter.FusionPivotal
import Canon.Lemmas.DrinfeldCenter.Regular
import Canon.Lemmas.FurtherTheory.FourthInvariant.KInvariant
import Canon.Lemmas.TensorCat.Picard.Nerve.SphereClasses
import Canon.Lemmas.TensorCat.RigidBilinear
import Canon.TensorCat.Picard.FourthKInvariant.Witnesses.TriangleFunctor

/-!
# The k-invariant of `BBrPic(D)`

The Brauer–Picard 2-group of a fusion category `D` consists of all invertible bimodule categories,
their equivalences and the isomorphisms of these.  The 2-truncation of its classifying space
`BBrPic(D)` is the classifying space of the Brauer–Picard categorical group.

* `FurtherTheory.FourthInvariant.bimodProjection`: the projection on the simplices of the nerves.
* `FurtherTheory.FourthInvariant.IsBrauerPicardKInvariant κ`: `κ` is the k-invariant of the
  projection.
* `FurtherTheory.FourthInvariant.existsUnique_isBrauerPicardKInvariant`: there is exactly one.

Over a non-degenerate braided fusion category `C` the invertible module categories are invertible
bimodule categories.

* `FurtherTheory.FourthInvariant.sectorFunctor t`: the functor from `Aut^br(C)` to the Brauer–Picard
  categorical group that sends a braided autoequivalence to its invertible module category.
* `FurtherTheory.FourthInvariant.IsBrauerPicardKInvariant.isFourthKInvariant_map`: along it the
  k-invariant of `BBrPic(C)` pulls back to that of `BPic(C)`.

The centre of a fusion category `D` is a non-degenerate braided fusion category.

* `FurtherTheory.FourthInvariant.centreCat D`: the centre as a tensor category.
-/

noncomputable section

namespace FurtherTheory.FourthInvariant

open CategoryTheory MonoidalCategory TensorCat TensorCat.BimodClass Simplicial Functor.LaxMonoidal

universe w

section BrauerPicard

variable {k : Type w} [Field k] {D : FinTensorCat.{w, w, w + 1} k}

variable (D) in
/-- The Brauer–Picard categorical group: the invertible bimodule categories over `D`, with the
isomorphism classes of their equivalences as morphisms. -/
abbrev BrauerPicardGroupoid :=
  (EquivClassCat.invertible D).FullSubcategory

/-- An invertible bimodule category as an object of the Brauer–Picard categorical group. -/
def bimodObject (M : (brauerPicardClass k D).Obj) : BrauerPicardGroupoid D :=
  ⟨⟨M.1⟩, M.2⟩

variable {M N L M₁ M₂ M₃ M₁₂ M₂₃ X : (brauerPicardClass k D).Obj}

/-- The product `c` of bimodule categories is the morphism `f`. -/
abbrev NamesProduct (c : FinBimodCat.Composite M.1 N.1 L.1)
    (f : bimodObject M ⊗ bimodObject N ⟶ bimodObject L) : Prop :=
  (brauerPicardPresentation D).Names (M := M) (N := N) (L := L) c (𝟙 _) (𝟙 _) (𝟙 _) f

/-- Every product is a morphism. -/
theorem exists_namesProduct (c : FinBimodCat.Composite M.1 N.1 L.1) : ∃ f, NamesProduct c f :=
  GroupPresentation.exists_names (M := M) (N := N) (L := L) trivial (IsEquiv.refl M)
    (IsEquiv.refl N) (IsEquiv.refl L)

/-- The class of a product `M ⊠ N ≃ L`, a morphism of the Brauer–Picard categorical group. -/
def productClass (c : FinBimodCat.Composite M.1 N.1 L.1) :
    bimodObject M ⊗ bimodObject N ⟶ bimodObject L :=
  (exists_namesProduct c).choose

/-- A product is its class. -/
theorem namesProduct_productClass (c : FinBimodCat.Composite M.1 N.1 L.1) :
    NamesProduct c (productClass c) :=
  (exists_namesProduct c).choose_spec

/-- Products with an associativity isomorphism have associative classes. -/
theorem productClass_assoc {cP : FinBimodCat.Composite M₁.1 M₂.1 M₁₂.1}
    {cX : FinBimodCat.Composite M₁₂.1 M₃.1 X.1} {cQ : FinBimodCat.Composite M₂.1 M₃.1 M₂₃.1}
    {cY : FinBimodCat.Composite M₁.1 M₂₃.1 X.1} (e : AssocIso cP cX cQ cY) :
    productClass cP ▷ bimodObject M₃ ≫ productClass cX =
      (α_ (bimodObject M₁) (bimodObject M₂) (bimodObject M₃)).hom ≫
        bimodObject M₁ ◁ productClass cQ ≫ productClass cY :=
  ((GroupPresentation.nonempty_assocIso_iff (IsEquiv.refl _).2 (namesProduct_productClass _)
    (namesProduct_productClass _) (namesProduct_productClass _)
    (namesProduct_productClass _)).1 ⟨e⟩).symm

variable {ι : Type} [Preorder ι]

/-- The **projection** of `BBrPic(D)` to the classifying space of the Brauer–Picard categorical group,
on simplices: it keeps the bimodule categories and the classes of their products, and forgets the
associativity isomorphisms. -/
def bimodProjection (x : (brauerPicardClass k D).Simplex ι) :
    Simplex (BrauerPicardGroupoid D) ι where
  edge i j p := bimodObject (x.edge i j p)
  triangle p q := productClass (x.triangle p q)
  triangle_assoc p q r := productClass_assoc (x.tetrahedron p q r)
  exists_unit _ := SharedLemmasB.NerveTruncation.exists_unit_of_mul _

/-- The projection is determined by the bimodule categories and the classes of the products. -/
theorem bimodProjection_eq_mk {x : SimplexFrame (brauerPicardClass k D) ι}
    {y : (brauerPicardClass k D).Simplex ι} (hy : y.toFrame = x)
    {T : ∀ {i j l : ι} (p : i ≤ j) (q : j ≤ l), bimodObject (x.edge i j p) ⊗
      bimodObject (x.edge j l q) ⟶ bimodObject (x.edge i l (p.trans q))} {h h'}
    (hT : ∀ {i j l : ι} (p : i ≤ j) (q : j ≤ l), productClass (x.triangle p q) = T p q) :
    bimodProjection y = ⟨fun i j p => bimodObject (x.edge i j p), T, h, h'⟩ := by
  subst hy
  refine (Simplex.mk.injEq ..).mpr ⟨rfl, heq_of_eq ?_⟩
  funext i j l p q
  exact hT p q

/-- The class `κ` is the **k-invariant of `BBrPic(D)`**, the space of all invertible bimodule
categories: over the classifying space of the Brauer–Picard categorical group, its 2-truncation, it
is the pullback of the path fibration over `K(k^×, 4)` along `κ`. -/
def IsBrauerPicardKInvariant
    (κ : classifyingCohomology (BrauerPicardGroupoid D) (Additive kˣ) 4) : Prop :=
  ∃ (c : (coboundary (BrauerPicardGroupoid D) (Additive kˣ) 4).ker)
    (u : (brauerPicardSSet D) _⦋3⦌ → Additive kˣ),
    classifyingCohomology.mk c = κ ∧
      (∀ x, ∑ i : Fin 5, (-1 : ℤ) ^ (i : ℕ) • u ((brauerPicardSSet D).δ i x) =
        c.1 (bimodProjection x)) ∧
      ∀ (x : (brauerPicardClass k D).Simplex (Fin 4)) (z : kˣ),
        u (x.scale z) = u x + Additive.ofMul z

section Named

variable {Y Z A B E AB BE W : BrauerPicardGroupoid D}

/-- A product with a given class. -/
def namedProduct (e : Y ⊗ Z ⟶ W) :
    FinBimodCat.Composite ((brauerPicardPresentation D).named Y)
      ((brauerPicardPresentation D).named Z) ((brauerPicardPresentation D).named W) :=
  ((brauerPicardPresentation D).tensor Y Z).postcomp ((brauerPicardPresentation D).map e)
    ((brauerPicardPresentation D).map_isEquiv e).2

theorem names_namedProduct (e : Y ⊗ Z ⟶ W) :
    (brauerPicardPresentation D).Names (namedProduct e) (𝟙 _) (𝟙 _) (𝟙 _) e :=
  IsInducedFunctor.of_iso (Bicategory.rightUnitor _).symm
    (((brauerPicardPresentation D).tensor Y Z).isInduced_postcomp _ _)

/-- Its class is the given one. -/
theorem productClass_namedProduct (e : Y ⊗ Z ⟶ W) :
    productClass (M := (brauerPicardPresentation D).obj Y)
      (N := (brauerPicardPresentation D).obj Z) (L := (brauerPicardPresentation D).obj W)
      (namedProduct e) = e :=
  GroupPresentation.Names.unique (IsEquiv.refl _).2 (namesProduct_productClass _)
    (names_namedProduct e)

/-- Products with associative classes have an associativity isomorphism. -/
theorem nonempty_assocIso_namedProduct (p : A ⊗ B ⟶ AB) (q : B ⊗ E ⟶ BE) (p' : AB ⊗ E ⟶ W)
    (q' : A ⊗ BE ⟶ W) (h : p ▷ E ≫ p' = (α_ A B E).hom ≫ A ◁ q ≫ q') :
    Nonempty (AssocIso (namedProduct p) (namedProduct p') (namedProduct q) (namedProduct q')) :=
  (GroupPresentation.nonempty_assocIso_iff (IsEquiv.refl _).2 (names_namedProduct p)
    (names_namedProduct p') (names_namedProduct q) (names_namedProduct q')).2 h.symm

/-- These products over a simplex, with associativity isomorphisms. -/
def namedPre (b : Simplex (BrauerPicardGroupoid D) ι) : PreSimplex (brauerPicardClass k D) ι where
  edge i j h := (brauerPicardPresentation D).obj (b.edge i j h)
  triangle h h' := namedProduct (b.triangle h h')
  tetrahedron p q r := (nonempty_assocIso_namedProduct _ _ _ _ (b.triangle_assoc p q r)).some

/-- A product is isomorphic to the one that its class gives. -/
theorem isInduced_namedProduct (c : FinBimodCat.Composite ((brauerPicardClass k D).toBimod M)
    ((brauerPicardClass k D).toBimod N) ((brauerPicardClass k D).toBimod L)) :
    c.IsInduced (namedProduct (productClass c)) (𝟙 _) (𝟙 _) (𝟙 _) :=
  (SharedLemmasB.PicardTruncation.names_eq_iff (IsEquiv.refl L) (namesProduct_productClass c)
    (names_namedProduct (productClass c))).1 rfl

end Named

variable [IsAlgClosed k] [IsFusion k D.carrier]
  {κ κ' : classifyingCohomology (BrauerPicardGroupoid D) (Additive kˣ) 4}

/-- The k-invariant of `BBrPic(D)` is one class. -/
theorem IsBrauerPicardKInvariant.unique (h : IsBrauerPicardKInvariant κ)
    (h' : IsBrauerPicardKInvariant κ') : κ = κ' := by
  have : Simple (𝟙_ D.carrier) := IsFusion.simple_unit k D.carrier
  obtain ⟨⟨c, u, rfl, hu, hs⟩, c', u', rfl, hu', hs'⟩ := And.intro h h'
  refine classifyingCohomology_mk_eq_mk (S := brauerPicardClass k D)
    (M := (brauerPicardPresentation D).obj) (t := fun e => namedProduct e) (fun _ => trivial)
    nonempty_assocIso_namedProduct (p := bimodProjection)
    (fun b y hy => bimodProjection_eq_mk hy fun p q => productClass_namedProduct _)
    (u := u) (u' := u') (fun x y z h => ?_) hu hu'
  obtain rfl : y = x.scale z := Simplex.toPre_injective h
  rw [hs, hs', add_sub_cancel_left, add_sub_cancel_left]

/-- The k-invariant of `BBrPic(D)` exists: it is the class of the phases by which the pentagons of
chosen associativity isomorphisms fail. -/
theorem exists_isBrauerPicardKInvariant :
    ∃ κ : classifyingCohomology (BrauerPicardGroupoid D) (Additive kˣ) 4,
      IsBrauerPicardKInvariant κ := by
  have : Simple (𝟙_ D.carrier) := IsFusion.simple_unit k D.carrier
  have hX {n : ℕ} (b : Simplex (BrauerPicardGroupoid D) (Fin n)) {i j l m o : Fin n} (p : i ≤ j)
      (q : j ≤ l) (r : l ≤ m) (s : m ≤ o) :
      (namedPre (pentatope b p q r s)).defect 0 1 2 3 4 = (namedPre b).defect i j l m o :=
    (namedPre b).defect_pullback _ (by decide : (0 : Fin 5) ≤ 1) (by decide : (1 : Fin 5) ≤ 2)
      (by decide : (2 : Fin 5) ≤ 3) (by decide : (3 : Fin 5) ≤ 4)
  let c : (coboundary (BrauerPicardGroupoid D) (Additive kˣ) 4).ker :=
    ⟨fun b => Additive.ofMul ((namedPre b).defect 0 1 2 3 4), mem_ker_coboundary_four
      fun x {_ _ _ _ _ _} h₁ h₂ h₃ h₄ h₅ => by
        simp only [hX]
        exact congrArg Additive.ofMul ((namedPre x).defect_cocycle h₁ h₂ h₃ h₄ h₅)⟩
  have hθ : ∀ {M N L : (brauerPicardClass k D).Obj}
      (c : FinBimodCat.Composite ((brauerPicardClass k D).toBimod M)
        ((brauerPicardClass k D).toBimod N) ((brauerPicardClass k D).toBimod L)),
      ∃ θ, c.IsInducedIso (namedProduct (productClass c)) (𝟙 _) (𝟙 _) (𝟙 _) θ :=
    fun c => isInduced_namedProduct c
  choose θ hθ using @hθ
  choose β hβ using fun {M₁ M₂ M₃ M₁₂ M₂₃ X : (brauerPicardClass k D).Obj}
      {cP : FinBimodCat.Composite ((brauerPicardClass k D).toBimod M₁)
        ((brauerPicardClass k D).toBimod M₂) ((brauerPicardClass k D).toBimod M₁₂)}
      {cX : FinBimodCat.Composite ((brauerPicardClass k D).toBimod M₁₂)
        ((brauerPicardClass k D).toBimod M₃) ((brauerPicardClass k D).toBimod X)}
      {cQ : FinBimodCat.Composite ((brauerPicardClass k D).toBimod M₂)
        ((brauerPicardClass k D).toBimod M₃) ((brauerPicardClass k D).toBimod M₂₃)}
      {cY : FinBimodCat.Composite ((brauerPicardClass k D).toBimod M₁)
        ((brauerPicardClass k D).toBimod M₂₃) ((brauerPicardClass k D).toBimod X)}
      (e : AssocIso cP cX cQ cY) =>
    AssocIso.exists_change_scalar_of_isEquivalence (IsEquiv.refl X).2 X.2 e
      (nonempty_assocIso_namedProduct _ _ _ _ (productClass_assoc e)).some _ (hθ cP) _ (hθ cX) _
      (hθ cQ) _ (hθ cY)
  have h₀ : (0 : Fin 4) ≤ 1 := by decide
  have h₁ : (1 : Fin 4) ≤ 2 := by decide
  have h₂ : (2 : Fin 4) ≤ 3 := by decide
  let b (x : (brauerPicardClass k D).Simplex (Fin 4)) : kˣ := β (x.tetrahedron h₀ h₁ h₂)
  refine ⟨_, c, fun x => Additive.ofMul (b x), rfl, fun x => ?_, fun x z => ?_⟩
  · refine (sum_bimodTetrahedron (fun x => Additive.ofMul (b x)) x).trans ?_
    have g₁ : (0 : Fin 5) ≤ 1 := by decide
    have g₂ : (1 : Fin 5) ≤ 2 := by decide
    have g₃ : (2 : Fin 5) ≤ 3 := by decide
    have g₄ : (3 : Fin 5) ≤ 4 := by decide
    have key : Additive.toMul (c.1 (bimodProjection x)) *
        (b (bimodTetrahedron x g₁ g₂ (g₃.trans g₄)) * b (bimodTetrahedron x (g₁.trans g₂) g₃ g₄)) =
          b (bimodTetrahedron x g₂ g₃ g₄) * b (bimodTetrahedron x g₁ (g₂.trans g₃) g₄) *
            b (bimodTetrahedron x g₁ g₂ g₃) :=
      (eq_mul_differential_order
        (M := fun {i j} p => (brauerPicardClass k D).toBimod (BimodClass.Simplex.edge x i j p))
        (M' := fun {i j} p => (brauerPicardClass k D).toBimod (BimodClass.Simplex.edge x i j p))
        (t := fun p q => x.triangle p q)
        (t' := fun p q => namedProduct (productClass (x.triangle p q)))
        (a := fun p q r => x.tetrahedron p q r)
        (a' := fun p q r => (namedPre (bimodProjection x)).tetrahedron p q r)
        (fun p => (BimodClass.Simplex.edge x _ _ p).2) (fun p => 𝟙 _)
        (fun p => (IsEquiv.refl _).2) (fun p q => θ (x.triangle p q)) (fun p q => hθ _)
        (fun p q r => β (x.tetrahedron p q r)) (fun p q r u v m => hβ (x.tetrahedron p q r) u v m)
        g₁ g₂ g₃ g₄ (z := 1) (z' := Additive.toMul (c.1 (bimodProjection x)))
        (fun u v m n => by
          rw [Units.val_one, one_smul]
          exact x.pentagon g₁ g₂ g₃ g₄ u v m n)
        ((namedPre (bimodProjection x)).pentagonAt_defect g₁ g₂ g₃ g₄)).trans (one_mul _)
    have key' := congrArg Additive.ofMul key
    simp only [ofMul_mul, ofMul_toMul] at key'
    rw [← sub_eq_zero] at key' ⊢
    rw [← neg_eq_zero, ← key']
    abel
  · exact (congrArg Additive.ofMul (change_scalar_smul (IsEquiv.refl _).2
      (BimodClass.Simplex.edge x _ _ _).2 (hβ (x.tetrahedron h₀ h₁ h₂))
      (hβ ((x.tetrahedron h₀ h₁ h₂).smul z)))).trans (add_comm _ _)

variable (D) in
/-- **`BBrPic(D)` has exactly one k-invariant.** -/
theorem existsUnique_isBrauerPicardKInvariant :
    ∃! κ : classifyingCohomology (BrauerPicardGroupoid D) (Additive kˣ) 4,
      IsBrauerPicardKInvariant κ := by
  obtain ⟨κ, hκ⟩ := exists_isBrauerPicardKInvariant (D := D)
  exact ⟨κ, hκ, fun κ' h => h.unique hκ⟩

end BrauerPicard

section Picard

variable {k : Type w} [Field k] [IsAlgClosed k] [CharZero k] {C : FinTensorCat.{w, w, w + 1} k}
  [BraidedCategory C.carrier] [IsFusion k C.carrier] {S : AutSectors C} (t : S.Identifications)

/-- The flux sector of a braided autoequivalence as an invertible bimodule category. -/
def sectorBimod (S : AutSectors C) (F : BraidedAutGroupoid k C.carrier) :
    (brauerPicardClass k C).Obj :=
  ⟨(S.module F).revBimod, S.isInvertible_revBimod F⟩

/-- The classes of the products of flux sectors are associative. -/
theorem isAssociative_productClass :
    IsAssociative (o := fun F => bimodObject (sectorBimod S F))
      fun {F F' F''} (e : F ⊗ F' ⟶ F'') => productClass (M := sectorBimod S F)
        (N := sectorBimod S F') (L := sectorBimod S F'') (t.1 e) := by
  obtain ⟨a⟩ := t.nonempty_associators
  exact fun {_ _ _ _ _ _} p q p' q' h => productClass_assoc (a p q p' q' h)

/-- The inclusion of the Picard categorical group in the Brauer–Picard one: the monoidal functor that
sends a braided autoequivalence `F` to its invertible module category `M_F` and, after the
tensorator, an isomorphism `F ∘ F' ≅ F''` to the class of the product `M_F ⊠ M_{F'} ≃ M_{F''}`. -/
def sectorFunctor : MonoidalFunctor (BraidedAutGroupoid k C.carrier) (BrauerPicardGroupoid C) :=
  triangleFunctor (isAssociative_productClass t)

/-- On products it is the class of the product of flux sectors. -/
theorem μ_sectorFunctor {F F' F'' : BraidedAutGroupoid k C.carrier} (e : F ⊗ F' ⟶ F'') :
    μ (sectorFunctor t).toFunctor F F' ≫ (sectorFunctor t).map e =
      productClass (M := sectorBimod S F) (N := sectorBimod S F') (L := sectorBimod S F'')
        (t.1 e) :=
  μ_triangleFunctor (isAssociative_productClass t) e

/-- Products of flux sectors with the same class carry the same isomorphism of autoequivalences. -/
theorem eq_of_productClass_eq {F F' F'' : BraidedAutGroupoid k C.carrier} {e e' : F ⊗ F' ⟶ F''}
    (h : productClass (M := sectorBimod S F) (N := sectorBimod S F') (L := sectorBimod S F'')
      (t.1 e) = productClass (M := sectorBimod S F) (N := sectorBimod S F')
        (L := sectorBimod S F'') (t.1 e')) : e = e' := by
  obtain ⟨p, Φ, hΦ, hp⟩ := t.exists_presentation
  have i : (t.1 e).IsInduced (t.1 e') (𝟙 _) (𝟙 _) (𝟙 _) :=
    (SharedLemmasB.PicardTruncation.names_eq_iff (L := sectorBimod S F'') (IsEquiv.refl _)
      (namesProduct_productClass _) (namesProduct_productClass _)).1 h
  have hp' : (p.tensor F F').IsInduced (t.1 e') (Φ F) (Φ F') (p.map e ≫ Φ F'') :=
    IsInducedFunctor.of_iso (Bicategory.rightUnitor (p.map e ≫ Φ F''))
      (IsInducedFunctor.congr (t.1 e').isBimoduleBalanced (Bicategory.rightUnitor (Φ F))
        (Bicategory.rightUnitor (Φ F')) (IsInducedFunctor.comp (hp e) i))
  obtain ⟨j⟩ := FinBimodCat.Composite.IsInduced.iso_of_iso hp' (hp e') (Iso.refl _) (Iso.refl _)
  obtain ⟨J, ⟨η⟩, -⟩ := FinBimodCat.exists_inverse_of_isEquivalence (Φ F'') (hΦ F'')
  exact p.map_injective ⟨(Bicategory.rightUnitor _).symm ≪≫
    Bicategory.whiskerLeftIso _ η.symm ≪≫ (Bicategory.associator _ _ _).symm ≪≫
    Bicategory.whiskerRightIso j J ≪≫ Bicategory.associator _ _ _ ≪≫
    Bicategory.whiskerLeftIso _ η ≪≫ Bicategory.rightUnitor _⟩

instance : (sectorFunctor t).Faithful :=
  faithful_triangleFunctor _ fun _ _ _ _ _ h => eq_of_productClass_eq t h

/-- **The k-invariant of `BBrPic(C)` pulls back to that of `BPic(C)`.** -/
theorem IsBrauerPicardKInvariant.isFourthKInvariant_map
    {κ : classifyingCohomology (BrauerPicardGroupoid C) (Additive kˣ) 4}
    (h : IsBrauerPicardKInvariant κ) :
    IsFourthKInvariant C (classifyingCohomology.map (sectorFunctor t) (Additive kˣ) 4 κ) := by
  have : Simple (𝟙_ C.carrier) := IsFusion.simple_unit k C.carrier
  obtain ⟨c', u, rfl, hu, hs⟩ := h
  obtain ⟨a⟩ := t.nonempty_associators
  obtain ⟨c, hc⟩ := AutSectors.exists_cocycle a
  let X {n : ℕ} (b : Simplex (BraidedAutGroupoid k C.carrier) (Fin n)) :
      PreSimplex (brauerPicardClass k C) (Fin n) :=
    ⟨⟨fun i j h => sectorBimod S (b.edge i j h), fun h h' => t.1 (b.triangle h h')⟩,
      fun p q r => a _ _ _ _ (b.triangle_assoc p q r)⟩
  obtain ⟨s, hs'⟩ := exists_defect_eq (S := brauerPicardClass k C) X (fun _ _ => rfl)
    (fun _ _ _ _ _ _ => trivial) (u := u) (AddMonoidHom.id _) (fun x y z h => by
      obtain rfl : y = x.scale z := Simplex.toPre_injective h
      exact hs x z) (c := fun b => c'.1 (b.map (sectorFunctor t))) fun b y hy =>
        (hu y).trans (congrArg c'.1 (bimodProjection_eq_mk hy fun p q => (μ_sectorFunctor t _).symm))
  have hd (b : Simplex (BraidedAutGroupoid k C.carrier) (Fin 5)) :
      (X b).defect 0 1 2 3 4 = Additive.toMul (c.1 b) := by
    have h₁ : (0 : Fin 5) ≤ 1 := by decide
    have h₂ : (1 : Fin 5) ≤ 2 := by decide
    have h₃ : (2 : Fin 5) ≤ 3 := by decide
    have h₄ : (3 : Fin 5) ≤ 4 := by decide
    exact (X b).defect_eq (p := h₁) (q := h₂) (r := h₃) (s := h₄) (hc b h₁ h₂ h₃ h₄)
  have key : classifyingCohomology.mk c = classifyingCohomology.map (sectorFunctor t)
      (Additive kˣ) 4 (classifyingCohomology.mk c') := by
    refine QuotientAddGroup.eq.2 (AddSubgroup.mem_addSubgroupOf.2 ?_)
    refine AddMonoidHom.mem_range.2 ⟨s, funext fun b => ?_⟩
    have h : c.1 b = c'.1 (Simplex.map (sectorFunctor t) b) - coboundary _ _ 3 s b :=
      (congrArg Additive.ofMul (hd b)).symm.trans (hs' b)
    change _ = -c.1 b + c'.1 (Simplex.map (sectorFunctor t) b)
    rw [h, neg_sub, sub_add_cancel]
  exact key ▸ AutSectors.isFourthKInvariant hc

end Picard

section Centre

variable {k : Type w} [Field k] [IsAlgClosed k] [CharZero k] (D : FinTensorCat.{w, w, w + 1} k)
  [IsFusion k D.carrier]

/-- The centre of a fusion category as a tensor category. -/
def centreCat : FinTensorCat.{w, w, w + 1} k :=
  haveI h : IsFusion k (DrinfeldCenter D.carrier) :=
    DrinfeldCenter.isFusion_of_isFusion_of_charZero k
  { carrier := DrinfeldCenter D.carrier
    isFiniteAbelian := IsMultifusion.toIsFiniteAbelian
    tensor_bilinear := isRightExactBilinear_curriedTensor_of_rigid k _ h.rigid
    rigid := h.rigid }

instance : BraidedCategory (centreCat D).carrier :=
  inferInstanceAs (BraidedCategory (DrinfeldCenter D.carrier))

instance : IsFusion k (centreCat D).carrier :=
  DrinfeldCenter.isFusion_of_isFusion_of_charZero k

/-- The centre is non-degenerate. -/
theorem hasTrivialMugerCenter_centreCat : HasTrivialMugerCenter (centreCat D).carrier :=
  letI := IsMultitensor.rigidCategory k D.carrier
  DrinfeldCenter.hasTrivialMugerCenter_of_isFusion k inferInstance

end Centre

end FurtherTheory.FourthInvariant

end
