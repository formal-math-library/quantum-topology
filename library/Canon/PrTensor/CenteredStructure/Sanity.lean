/-
Tests for centered structures on a bimodule category.
-/
import Canon.Lemmas.PrTensor.EilenbergWatts
import Canon.Lemmas.PrTensor.PrCells
import Canon.Lemmas.PrTensor.PrComparison
import Canon.PrTensor.Centered.Sanity
import Canon.PrTensor.CenteredStructure

/-!
# Tests for centered structures on a bimodule category

* The centered structures on a bimodule category `M` are the centered bimodule categories of
  `PrTensor.CenteredBimod` with underlying bimodule category `M`, each by exactly one.
* A centered structure is natural in each variable separately, and at the unit pair it is
  the composite of the unit constraints of the central functors and the unitors of the two
  actions.
* Example: the half-braidings of a central algebra on its identity bimodule; over the vector
  spaces they send `(v ⊗ w) ⊗ x` to `x ⊗ (v ⊗ w)`.
* What fails: a scalar multiple `c • σ` of the half-braidings is a centered structure on the
  identity bimodule only for `c = 1`, so twice the symmetries of the rational vector spaces
  are not one.
* Every centered structure on the identity bimodule is the family of half-braidings
  precomposed with exactly one monoidal automorphism of the central functor; for the
  representations of a commutative group the action of an element other than the unit gives
  a second centered structure.
* The composite in which the two acting pairs cross, the third diagram as the source prints
  it, differs from the centered structure of the tensor product by the double braiding, and
  for the Klein four-group representations with their braiding that is not symmetric the
  half-braidings do not satisfy it.
* A family of isomorphisms is a centered structure in the sense of this file exactly when it
  is one in the sense of `CategoryTheory.Pr.CenteredStructure`.
* The notion of the source, for algebras central over `A` alone: on the pairs `(a, 𝟙)` the
  central functors are central functors on `A`, and every centered structure gives back an
  `A`-centered structure, the isomorphisms `η_{(a, 𝟙), m}` with the conditions (1), (2), (3)
  for the objects of `A`; on the identity bimodule these are the half-braidings `σ^C_{a,c}`.
* When the second braided tensor category is that of the vector spaces, a centered structure
  is determined by the isomorphisms `η_{(a, k), m}` for the objects `a` of `A`.
-/

namespace PrTensor

open CategoryTheory MonoidalCategory

open Functor.LaxMonoidal Functor.OplaxMonoidal

open scoped MonoidalLeftAction MonoidalRightAction

universe u

variable {k : Type u} [Field k] {A B : BrTensCat k} {C D : CentralAlg A B}

namespace CenteredStructure

/-! ### The link with centered bimodule categories -/

/-- A bimodule category with a centered structure is a centered bimodule category. -/
def toCenteredBimod {M : BimodCatB C.toTensCat D.toTensCat} (s : CenteredStructure C D M) :
    CenteredBimod C D where
  toBimodCatB := M
  centering := s.centering
  centering_naturality := s.centering_naturality
  centering_left := s.centering_left
  centering_right := s.centering_right
  centering_tensor := s.centering_tensor

/-- The centered structure of a centered bimodule category, on its underlying bimodule
category. -/
def ofCenteredBimod (N : CenteredBimod C D) : CenteredStructure C D N.toBimodCatB where
  centering := N.centering
  centering_naturality := N.centering_naturality
  centering_left := N.centering_left
  centering_right := N.centering_right
  centering_tensor := N.centering_tensor

/-- The centered structures on a bimodule category `M` are the centered bimodule categories
whose underlying bimodule category is `M`. -/
def equivCenteredBimod (M : BimodCatB C.toTensCat D.toTensCat) :
    CenteredStructure C D M ≃ {N : CenteredBimod C D // N.toBimodCatB = M} where
  toFun s := ⟨s.toCenteredBimod, rfl⟩
  invFun N := N.2 ▸ ofCenteredBimod N.1
  left_inv _ := rfl
  right_inv := by
    rintro ⟨N, rfl⟩
    rfl

/-- Every centered bimodule category comes from exactly one centered structure on its
underlying bimodule category. -/
theorem existsUnique_toCenteredBimod_eq (N : CenteredBimod C D) :
    ∃! s : CenteredStructure C D N.toBimodCatB, s.toCenteredBimod = N := by
  refine ⟨ofCenteredBimod N, rfl, fun s hs => ?_⟩
  exact (equivCenteredBimod N.toBimodCatB).injective (Subtype.ext hs)

/-! ### Naturality in each variable and the unit pair -/

variable {M : BimodCatB C.toTensCat D.toTensCat}

/-- A centered structure is natural in the acting pair, for a fixed object of the bimodule
category. -/
theorem actionHomLeft_comp_centering (s : CenteredStructure C D M)
    {p p' : A.carrier × B.bop.carrier} (f : p ⟶ p') (m : M.carrier) :
    (C.functor.map f).f ⊵ₗ m ≫ (s.centering p' m).hom =
      (s.centering p m).hom ≫ m ⊴ᵣ (D.functor.map f).f :=
  PrTensorLemmas.centering_naturality_left s.toCenteredBimod f m

/-- A centered structure is natural in the object of the bimodule category, for a fixed
acting pair. -/
theorem actionHomRight_comp_centering (s : CenteredStructure C D M)
    (p : A.carrier × B.bop.carrier) {m m' : M.carrier} (g : m ⟶ m') :
    (C.functor.obj p).1 ⊴ₗ g ≫ (s.centering p m').hom =
      (s.centering p m).hom ≫ g ⊵ᵣ (D.functor.obj p).1 :=
  PrTensorLemmas.centering_naturality_right s.toCenteredBimod p g

/-- At the unit pair a centered structure is forced: it is the composite of the unit
constraints of the two central functors and the unitors of the two actions. -/
theorem centering_tensorUnit (s : CenteredStructure C D M) (m : M.carrier) :
    (s.centering (𝟙_ (A.carrier × B.bop.carrier)) m).hom =
      ((η C.functor).f ⊵ₗ m) ≫ (λₗ m).hom ≫ (ρᵣ m).inv ≫ (m ⊴ᵣ (ε D.functor).f) :=
  CenteredBimod.centering_tensorUnit s.toCenteredBimod m

/-! ### The identity bimodule -/

/-- The half-braidings of the central structure of a central algebra `C` are a centered
structure on the identity bimodule of `C`. -/
def regular (C : CentralAlg A B) : CenteredStructure C C (BimodCatB.regular C.toTensCat) :=
  ofCenteredBimod (CenteredBimod.regular C)

/-- On the identity bimodule of every central algebra there is a centered structure made of
the half-braidings of the central structure. -/
theorem exists_centering_eq_halfBraiding (C : CentralAlg A B) :
    ∃ s : CenteredStructure C C (BimodCatB.regular C.toTensCat),
      ∀ (p : A.carrier × B.bop.carrier) (m : C.carrier),
        s.centering p m = (C.functor.obj p).2.β m :=
  ⟨regular C, fun _ _ => rfl⟩

/-- Over the vector spaces, as a central algebra over themselves, the centered structure of
the identity bimodule at the pair `(V, W)` and the vector space `X` is the isomorphism
`(V ⊗ W) ⊗ X ≅ X ⊗ (V ⊗ W)` that sends `(v ⊗ w) ⊗ x` to `x ⊗ (v ⊗ w)`. -/
theorem regular_vect_centering_apply (k : Type u) [Field k] (V W X : ModuleCat.{u} k) (v : V)
    (w : W) (x : X) :
    ((regular (PrTensorLemmas.regularCentralAlg (BrTensCat.vect k))).centering (V, W) X).hom.hom
        ((v ⊗ₜ[k] w) ⊗ₜ[k] x : TensorProduct k (TensorProduct k V W) X) =
      (x ⊗ₜ[k] (v ⊗ₜ[k] w) : TensorProduct k X (TensorProduct k V W)) :=
  rfl

/-- On the identity bimodule of a central algebra `C` whose unit object is not zero, the
scalar multiple `c • σ` of the half-braidings is a centered structure exactly when `c = 1`:
condition (3) at the unit pair gives `c = c * c`, and a centered structure is invertible. So
twice the half-braidings, their negatives and the zero morphisms are not centered
structures. -/
theorem exists_centering_eq_smul_iff (C : CentralAlg A B)
    (hC : ¬ Limits.IsZero (𝟙_ C.carrier)) (c : k) :
    (∃ s : CenteredStructure C C (BimodCatB.regular C.toTensCat),
      ∀ (p : A.carrier × B.bop.carrier) (m : C.carrier),
        (s.centering p m).hom = c • ((C.functor.obj p).2.β m).hom) ↔ c = 1 := by
  rw [← CenteredBimod.exists_regular_smul_iff C hC c]
  constructor
  · rintro ⟨s, hs⟩
    exact ⟨s.toCenteredBimod, rfl, heq_of_eq (funext fun p => funext fun m => hs p m)⟩
  · rintro ⟨⟨Mb, cent, h1, h2, h3, h4⟩, hN, h⟩
    dsimp only at hN h
    subst hN
    exact ⟨ofCenteredBimod ⟨_, cent, h1, h2, h3, h4⟩,
      fun p m => congrFun (congrFun (eq_of_heq h) p) m⟩

/-- Over the rational vector spaces, twice the symmetries are not a centered structure on the
identity bimodule. -/
theorem not_exists_centering_eq_two_smul_vect_rat :
    ¬ ∃ s : CenteredStructure (PrTensorLemmas.regularCentralAlg (BrTensCat.vect ℚ))
        (PrTensorLemmas.regularCentralAlg (BrTensCat.vect ℚ))
        (BimodCatB.regular (PrTensorLemmas.regularCentralAlg (BrTensCat.vect ℚ)).toTensCat),
      ∀ (p : (BrTensCat.vect ℚ).carrier × (BrTensCat.vect ℚ).bop.carrier)
        (m : (BrTensCat.vect ℚ).carrier),
        (s.centering p m).hom = (2 : ℚ) •
          (((PrTensorLemmas.regularCentralAlg (BrTensCat.vect ℚ)).functor.obj p).2.β m).hom :=
  fun h => by
    have h2 := (exists_centering_eq_smul_iff (PrTensorLemmas.regularCentralAlg (BrTensCat.vect ℚ))
      (PrTensorLemmas.not_isZero_tensorUnit_moduleCat ℚ) 2).1 h
    norm_num at h2

/-! ### All centered structures on the identity bimodule -/

/-- Every centered structure on the identity bimodule of a central algebra `C` is the family
of half-braidings precomposed with a monoidal automorphism of the central functor, and the
automorphism is unique. -/
theorem existsUnique_iso_centering_eq (C : CentralAlg A B)
    (s : CenteredStructure C C (BimodCatB.regular C.toTensCat)) :
    ∃! θ : C.functor ≅ C.functor, NatTrans.IsMonoidal θ.hom ∧
      ∀ (p : A.carrier × B.bop.carrier) (m : C.carrier),
        (s.centering p m).hom = ((θ.hom.app p).f ▷ m) ≫ ((C.functor.obj p).2.β m).hom := by
  obtain ⟨θ, hθ, h⟩ := PrTensorLemmas.exists_iso_eq_whiskerRight_comp_halfBraiding C.functor
    s.centering (fun f g => s.centering_naturality f g) (fun p c m => s.centering_left p c m)
    (fun p m d => s.centering_right p m d) (fun p q m => s.centering_tensor p q m)
  refine ⟨θ, ⟨hθ, h⟩, ?_⟩
  rintro θ' ⟨-, h'⟩
  apply Iso.ext
  apply PrTensorLemmas.natTrans_ext_of_whiskerRight_comp_halfBraiding
  intro p
  rw [← h' p (𝟙_ _), ← h p (𝟙_ _)]

/-- A centered structure precomposed with the action of a monoidal automorphism `θ` of the
central functor of `C` is a centered structure on the same bimodule category. -/
def twist {M : BimodCatB C.toTensCat D.toTensCat} (s : CenteredStructure C D M)
    (θ : C.functor ≅ C.functor) [NatTrans.IsMonoidal θ.hom] : CenteredStructure C D M :=
  ofCenteredBimod (s.toCenteredBimod.twist θ)

attribute [local instance] PrTensorLemmas.isMonoidal_centralAut in
/-- A bimodule category can carry several centered structures: on the identity bimodule of the
representations of a commutative group `G`, the half-braidings precomposed with the action of
an element `g ≠ 1` are a centered structure other than the half-braidings. -/
theorem twist_regular_centralAut_ne (k : Type u) [Field k] {G : Type} [CommGroup G] {g : G}
    (hg : g ≠ 1) :
    (regular (PrTensorLemmas.regularCentralAlg (PrTensorLemmas.repBrTensCat k G))).twist
        (PrTensorLemmas.centralAut k g) ≠
      regular (PrTensorLemmas.regularCentralAlg (PrTensorLemmas.repBrTensCat k G)) := fun h =>
  CenteredBimod.twist_regular_centralAut_ne k hg (congrArg toCenteredBimod h)

/-! ### Condition (3) and the double braiding -/

/-- The composite in which the two acting pairs cross, the third diagram as the source prints
it: `η_{p, F_C (q) ⊙ₗ m}` followed by `η_{q, m ⊙ᵣ F_D (p)}`, as a morphism from
`F_C (p ⊗ q) ⊙ₗ m` to `m ⊙ᵣ F_D (p ⊗ q)`. -/
noncomputable abbrev centeringCrossed {M : BimodCatB C.toTensCat D.toTensCat}
    (s : CenteredStructure C D M) (p q : A.carrier × B.bop.carrier) (m : M.carrier) :
    (C.functor.obj (p ⊗ q)).1 ⊙ₗ m ⟶ m ⊙ᵣ (D.functor.obj (p ⊗ q)).1 :=
  CenteredBimod.centeringCrossed s.toCenteredBimod p q m

/-- The crossing composite is the centered structure of `p ⊗ q` followed by the action of the
image under `F_D` of the double braiding of `p` and `q`. -/
theorem centeringCrossed_eq (s : CenteredStructure C D M) (p q : A.carrier × B.bop.carrier)
    (m : M.carrier) :
    s.centeringCrossed p q m =
      (s.centering (p ⊗ q) m).hom ≫
        (m ⊴ᵣ (D.functor.map (CenteredBimod.doubleBraiding p q)).f) :=
  CenteredBimod.centering_crossed s.toCenteredBimod p q m

/-- The crossing composite is the centered structure of `p ⊗ q` exactly when the image of the
double braiding of `p` and `q` acts on `m` by the identity. -/
theorem centeringCrossed_eq_centering_iff (s : CenteredStructure C D M)
    (p q : A.carrier × B.bop.carrier) (m : M.carrier) :
    s.centeringCrossed p q m = (s.centering (p ⊗ q) m).hom ↔
      m ⊴ᵣ (D.functor.map (CenteredBimod.doubleBraiding p q)).f =
        𝟙 (m ⊙ᵣ (D.functor.obj (p ⊗ q)).1) :=
  CenteredBimod.centering_crossed_eq_iff s.toCenteredBimod p q m

/-- For the identity bimodule of the Klein four-group representations with their braiding that
is not symmetric, the crossing composite of the half-braidings is not the half-braiding of the
tensor product: with the third diagram as the source prints it, the identity bimodule would
carry no centered structure made of the half-braidings. -/
theorem exists_centeringCrossed_ne_klein (k : Type u) [Field k] [NeZero (2 : k)] :
    ∃ (p q : (BrTensCat.klein k).carrier × (BrTensCat.klein k).bop.carrier)
      (m : (BrTensCat.klein k).carrier),
      (regular (PrTensorLemmas.regularCentralAlg (BrTensCat.klein k))).centeringCrossed p q m ≠
        ((regular (PrTensorLemmas.regularCentralAlg (BrTensCat.klein k))).centering
          (p ⊗ q) m).hom :=
  CenteredBimod.exists_centering_crossed_ne_klein k

/-! ### The link with the older development -/

/-- The central functor of a central algebra `C`, with values in the Drinfeld centre of the
tensor category of `C` in `CategoryTheory.Pr`: the same functor. -/
abbrev prFunctor (C : CentralAlg A B) :
    A.carrier × B.bop.carrier ⥤ Center (PrTensorLemmas.toPr C.toTensCat).carrier :=
  C.functor

/-- The central functor of a central algebra is monoidal as a functor to that centre, by the
same structure. -/
@[instance_reducible]
def prFunctorMonoidal (C : CentralAlg A B) : (prFunctor C).Monoidal :=
  C.monoidal

attribute [local instance] prFunctorMonoidal

/-- A family of isomorphisms `η_{p,m}` is a centered structure on the bimodule category `M` in
the sense of this file exactly when it is one in the sense of
`CategoryTheory.Pr.CenteredStructure`, for the central functors of `C` and `D` and for `M` as
a bimodule category of that development. -/
theorem exists_centering_eq_iff_exists_pr_centeredStructure
    (M : BimodCatB C.toTensCat D.toTensCat)
    (η : ∀ (p : A.carrier × B.bop.carrier) (m : M.carrier),
      (C.functor.obj p).1 ⊙ₗ m ≅ m ⊙ᵣ (D.functor.obj p).1) :
    (∃ s : CenteredStructure C D M, s.centering = η) ↔
      ∃ S : CategoryTheory.Pr.CenteredStructure (prFunctor C) (prFunctor D)
        (PrTensorLemmas.bimodToPr M), S.η = η := by
  constructor
  · rintro ⟨s, rfl⟩
    exact ⟨⟨s.centering,
      fun f m => PrTensorLemmas.centering_naturality_left s.toCenteredBimod f m,
      fun p _ _ g => PrTensorLemmas.centering_naturality_right s.toCenteredBimod p g,
      s.centering_left, s.centering_right, s.centering_tensor⟩, rfl⟩
  · rintro ⟨S, rfl⟩
    exact ⟨⟨S.η, fun f g => PrTensorLemmas.centeredStructure_naturality S f g,
      S.action_left, S.action_right, S.tensor⟩, rfl⟩

/-! ### Algebras central over `A` alone: the notion of the source -/

/-- The inclusion `a ↦ (a, 𝟙)` of the braided tensor category `A` into the acting pairs. -/
def inclLeft (A B : BrTensCat k) : A.carrier ⥤ A.carrier × B.bop.carrier where
  obj a := (a, 𝟙_ B.bop.carrier)
  map f := Prod.mkHom f (𝟙 _)
  map_id _ := rfl
  map_comp f g := by
    ext
    · rfl
    · exact (Category.comp_id _).symm

/-- The inclusion `a ↦ (a, 𝟙)` is monoidal: `(a, 𝟙) ⊗ (a', 𝟙) = (a ⊗ a', 𝟙 ⊗ 𝟙)` is identified
with `(a ⊗ a', 𝟙)` by the unitor of the unit. -/
@[instance_reducible]
def inclLeftMonoidal (A B : BrTensCat k) : (inclLeft A B).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := Iso.refl _
      μIso := fun a a' => Iso.prod (Iso.refl (a ⊗ a')) (λ_ (𝟙_ B.bop.carrier))
      μIso_hom_natural_left := fun f a => by
        ext
        · simp [inclLeft]
        · simp [inclLeft]
      μIso_hom_natural_right := fun a f => by
        ext
        · simp [inclLeft]
        · simp [inclLeft]
      associativity := fun a b c => by
        ext
        · simp [inclLeft]
        · simp only [inclLeft, prodMonoidal_tensorObj, Iso.prod_hom, Iso.refl_hom,
            prodMonoidal_whiskerRight, id_whiskerRight, whiskerRight_id, prod_comp,
            Category.id_comp, Category.comp_id, Category.assoc, prodMonoidal_associator,
            prodMonoidal_whiskerLeft, whiskerLeft_id, id_whiskerLeft, Iso.hom_inv_id]
          monoidal
      left_unitality := fun a => by
        ext
        · simp [inclLeft]
        · simp [inclLeft]
      right_unitality := fun a => by
        ext
        · simp [inclLeft]
        · simp [inclLeft, unitors_equal] }

attribute [local instance] inclLeftMonoidal

/-- In a bimodule category, a composite that begins with the left action of a morphism and
ends with the right action of one absorbs a further morphism at either end. -/
theorem actionHomLeft_comp_comp_actionHomRight {C' D' M' : Type*} [Category C']
    [MonoidalCategory C'] [Category D'] [MonoidalCategory D'] [Category M']
    [MonoidalLeftAction C' M'] [MonoidalRightAction D' M'] {x x' x'' : C'} {y y' y'' : D'}
    {m n₁ n₂ n₃ n₄ : M'} (l₀ : x' ⟶ x'') (l₁ : x'' ⟶ x) (t₁ : x ⊙ₗ m ⟶ n₁) (t₂ : n₁ ⟶ n₂)
    (t₃ : n₂ ⟶ n₃) (t₄ : n₃ ⟶ n₄) (t₅ : n₄ ⟶ m ⊙ᵣ y) (r₁ : y ⟶ y'') (r₀ : y'' ⟶ y') :
    (l₀ ⊵ₗ m) ≫ ((l₁ ⊵ₗ m) ≫ t₁ ≫ t₂ ≫ t₃ ≫ t₄ ≫ t₅ ≫ (m ⊴ᵣ r₁)) ≫ (m ⊴ᵣ r₀) =
      ((l₀ ≫ l₁) ⊵ₗ m) ≫ t₁ ≫ t₂ ≫ t₃ ≫ t₄ ≫ t₅ ≫ (m ⊴ᵣ (r₁ ≫ r₀)) := by
  simp only [MonoidalLeftAction.comp_actionHomLeft, MonoidalRightAction.actionHomRight_comp,
    Category.assoc]

/-- Condition (3) of the source, for objects `a`, `b` of `A` alone. Write `F_C (a)` for
`F_C (a, 𝟙)` and `F_D (a)` for `F_D (a, 𝟙)`: these are tensor functors on `A`, by the
identification `(a, 𝟙) ⊗ (b, 𝟙) ≅ (a ⊗ b, 𝟙)`. Then `η_{a ⊗ b, m}` is `F_C (a) ⊙ₗ η_{b,m}`
followed by `η_{a,m} ⊙ᵣ F_D (b)`, up to the associators and the tensor structures of `F_C` and
`F_D` on `A`. -/
theorem centering_inclLeft_tensor {M : BimodCatB C.toTensCat D.toTensCat}
    (s : CenteredStructure C D M) (a b : A.carrier) (m : M.carrier) :
    (s.centering ((inclLeft A B).obj (a ⊗ b)) m).hom =
      ((δ (inclLeft A B ⋙ C.functor) a b).f ⊵ₗ m) ≫
        (αₗ (C.functor.obj ((inclLeft A B).obj a)).1 (C.functor.obj ((inclLeft A B).obj b)).1
          m).hom ≫
        ((C.functor.obj ((inclLeft A B).obj a)).1 ⊴ₗ
          (s.centering ((inclLeft A B).obj b) m).hom) ≫
          (TensorCat.BimoduleCategory.middleAssocIso (C.functor.obj ((inclLeft A B).obj a)).1 m
            (D.functor.obj ((inclLeft A B).obj b)).1).inv ≫
            ((s.centering ((inclLeft A B).obj a) m).hom ⊵ᵣ
              (D.functor.obj ((inclLeft A B).obj b)).1) ≫
              (αᵣ m (D.functor.obj ((inclLeft A B).obj a)).1
                (D.functor.obj ((inclLeft A B).obj b)).1).inv ≫
                (m ⊴ᵣ (μ (inclLeft A B ⋙ D.functor) a b).f) := by
  have hn := actionHomLeft_comp_centering s (δ (inclLeft A B) a b) m
  have hδμ : (D.functor.map (δ (inclLeft A B) a b)).f ≫
      (D.functor.map (μ (inclLeft A B) a b)).f = 𝟙 _ := by
    rw [← Center.comp_f, ← Functor.map_comp, Functor.Monoidal.δ_μ,
      CategoryTheory.Functor.map_id]
    rfl
  have h1 : (s.centering ((inclLeft A B).obj (a ⊗ b)) m).hom =
      (C.functor.map (δ (inclLeft A B) a b)).f ⊵ₗ m ≫
        (s.centering ((inclLeft A B).obj a ⊗ (inclLeft A B).obj b) m).hom ≫
          m ⊴ᵣ (D.functor.map (μ (inclLeft A B) a b)).f := by
    rw [← Category.assoc, hn, Category.assoc, ← MonoidalRightAction.actionHomRight_comp, hδμ,
      MonoidalRightAction.actionHomRight_id, Category.comp_id]
  refine h1.trans ?_
  rw [s.centering_tensor]
  exact actionHomLeft_comp_comp_actionHomRight _ _ _ _ _ _ _ _ _

/-- The notion of the source, for algebras central over `A` alone. The source has one braided
tensor category `A`, central functors `F_C : A → C` and `F_D : A → D` and isomorphisms
`η_{a,m}` for the objects `a` of `A`. Here the central functors are given on pairs; on the
pairs `(a, 𝟙)` they are central functors `a ↦ F_C (a, 𝟙)` and `a ↦ F_D (a, 𝟙)` on `A`, and
every centered structure gives back an `A`-centered structure of the source: the isomorphisms
`η_{(a, 𝟙), m}` are natural in `a` and in `m` and satisfy (1), (2) and (3) for the objects of
`A`, which is what `CategoryTheory.Pr.CenteredStructure` with the acting category `A` says. -/
theorem exists_pr_centeredStructure_inclLeft (M : BimodCatB C.toTensCat D.toTensCat)
    (s : CenteredStructure C D M) :
    ∃ S : CategoryTheory.Pr.CenteredStructure (inclLeft A B ⋙ prFunctor C)
        (inclLeft A B ⋙ prFunctor D) (PrTensorLemmas.bimodToPr M),
      ∀ (a : A.carrier) (m : M.carrier), S.η a m = s.centering (a, 𝟙_ B.bop.carrier) m :=
  ⟨⟨fun a m => s.centering ((inclLeft A B).obj a) m,
    fun f m => PrTensorLemmas.centering_naturality_left s.toCenteredBimod
      ((inclLeft A B).map f) m,
    fun a _ _ g => PrTensorLemmas.centering_naturality_right s.toCenteredBimod
      ((inclLeft A B).obj a) g,
    fun _ c m => s.centering_left _ c m, fun _ m d => s.centering_right _ m d,
    fun a b m => centering_inclLeft_tensor s a b m⟩, fun _ _ => rfl⟩

/-- Example for algebras central over `A` alone: on the identity bimodule of a central
algebra `C` the half-braidings `σ^C_{a,c} : F_C (a) ⊗ c ≅ c ⊗ F_C (a)` of the objects of `A`
are an `A`-centered structure of the source. -/
theorem exists_pr_centeredStructure_inclLeft_regular (C : CentralAlg A B) :
    ∃ S : CategoryTheory.Pr.CenteredStructure (inclLeft A B ⋙ prFunctor C)
        (inclLeft A B ⋙ prFunctor C) (PrTensorLemmas.bimodToPr (BimodCatB.regular C.toTensCat)),
      ∀ (a : A.carrier) (c : C.carrier),
        S.η a c = ((inclLeft A B ⋙ prFunctor C).obj a).2.β c := by
  obtain ⟨S, hS⟩ := exists_pr_centeredStructure_inclLeft _ (regular C)
  exact ⟨S, fun a c => hS a c⟩

/-- The case of the source, the second braided tensor category being that of the vector
spaces: the algebras are then central over `A ⊠ Vect`, which is `A`, and a centered structure
is determined by its isomorphisms `η_{(a, k), m}` for the objects `a` of `A` alone. So over
the vector spaces nothing is lost in passing to the `A`-centered structure of the source. -/
theorem ext_of_vect {A : BrTensCat k} {C D : CentralAlg A (BrTensCat.vect k)}
    {M : BimodCatB C.toTensCat D.toTensCat} (s t : CenteredStructure C D M)
    (h : ∀ (a : A.carrier) (m : M.carrier),
      s.centering (a, 𝟙_ (ModuleCat.{u} k)) m = t.centering (a, 𝟙_ (ModuleCat.{u} k)) m) :
    s = t := by
  have key : ∀ (p : A.carrier × (BrTensCat.vect k).bop.carrier) (m : M.carrier),
      s.centering p m = t.centering p m := by
    rintro ⟨a, V⟩ m
    let G : ModuleCat.{u} k ⥤ M.carrier :=
      (Functor.curry.obj (C.functor ⋙ Center.forget C.carrier)).obj a ⋙
        (MonoidalLeftAction.curriedAction C.carrier M.carrier).flip.obj m
    let G' : ModuleCat.{u} k ⥤ M.carrier :=
      (Functor.curry.obj (D.functor ⋙ Center.forget D.carrier)).obj a ⋙
        (MonoidalRightAction.curriedAction D.carrier M.carrier).flip.obj m
    have hG : ∀ ι : Type u, Limits.PreservesColimitsOfShape (Discrete ι) G := fun ι => by
      have h1 : Limits.PreservesColimitsOfSize.{u, u}
          ((Functor.curry.obj (C.functor ⋙ Center.forget C.carrier)).obj a) :=
        (C.isCocontinuousBilinear.1 a).2.2
      have h2 : Limits.PreservesColimitsOfSize.{u, u}
          ((MonoidalLeftAction.curriedAction C.carrier M.carrier).flip.obj m) :=
        (M.leftAction_bilinear.2 m).2.2
      have h4 : Limits.PreservesColimitsOfShape (Discrete ι)
          ((MonoidalLeftAction.curriedAction C.carrier M.carrier).flip.obj m) :=
        h2.preservesColimitsOfShape
      have h5 : Limits.PreservesColimitsOfShape (Discrete ι)
          ((Functor.curry.obj (C.functor ⋙ Center.forget C.carrier)).obj a) :=
        h1.preservesColimitsOfShape
      exact @Limits.comp_preservesColimitsOfShape _ _ _ _ _ _ _ _ _ _ h5 h4
    let α : G ⟶ G' :=
      { app := fun W => (s.centering (a, W) m).hom
        naturality := fun W W' f => by
          have h1 : ((C.functor.map (Prod.mkHom (𝟙 a) f)).f ⊵ₗ m) ≫ (s.centering (a, W') m).hom =
              (s.centering (a, W) m).hom ≫ (m ⊴ᵣ (D.functor.map (Prod.mkHom (𝟙 a) f)).f) := by
            simpa using
              s.centering_naturality (p := (a, W)) (p' := (a, W')) (Prod.mkHom (𝟙 a) f) (𝟙 m)
          exact h1 }
    let β : G ⟶ G' :=
      { app := fun W => (t.centering (a, W) m).hom
        naturality := fun W W' f => by
          have h1 : ((C.functor.map (Prod.mkHom (𝟙 a) f)).f ⊵ₗ m) ≫ (t.centering (a, W') m).hom =
              (t.centering (a, W) m).hom ≫ (m ⊴ᵣ (D.functor.map (Prod.mkHom (𝟙 a) f)).f) := by
            simpa using
              t.centering_naturality (p := (a, W)) (p' := (a, W')) (Prod.mkHom (𝟙 a) f) (𝟙 m)
          exact h1 }
    have hαβ : α = β := PrTensorLemmas.natTrans_ext_of_app_unit (congrArg Iso.hom (h a m))
    exact Iso.ext (congrArg (fun τ => τ.app V) hαβ)
  have hc : s.centering = t.centering := funext fun p => funext fun m => key p m
  cases s
  cases t
  cases hc
  rfl

end CenteredStructure

end PrTensor
