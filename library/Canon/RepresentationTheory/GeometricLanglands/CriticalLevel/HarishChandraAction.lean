import Canon.RepresentationTheory.GeometricLanglands.CriticalLevel.CentralCharacter
import Canon.RepresentationTheory.HarishChandraModule.Profinite
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.Algebra.Homology.DerivedCategory.Basic
import Mathlib.Algebra.Lie.CartanSubalgebra
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.Algebra.Lie.Semisimple.Defs
import Mathlib.Algebra.Lie.Sl2
import Mathlib.CategoryTheory.Abelian.Subcategory
import Mathlib.CategoryTheory.Linear.LinearFunctor
import Mathlib.CategoryTheory.Monad.Algebra
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.RingTheory.Coalgebra.Convolution
import Mathlib.RingTheory.HopfAlgebra.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.TensorProduct.Maps

universe t w v u s

noncomputable section

open CategoryTheory Limits

attribute [local instance 100] LieRing.ofAssociativeRing

namespace LieAlgebra

/-- The Lie data of a connected pro-algebraic group `K = K_red ⋉ K⁰` over a field of characteristic
`0`, inside a Lie algebra `L ⊇ Lie K` (`ĝ_κ`). Here `K_red` is split reductive, with Lie algebra
`levi`, Cartan subalgebra `torus` (`𝔥`) and the characters of its maximal torus as `weights`, a
lattice in `𝔥*`; and `K⁰` is pro-unipotent, with Lie algebra `nil`, the limit of its quotients by
the ideals `Lie K⁰_n`. For the Iwahori group `I` these are `𝔥`, `Lie I⁰` and
`Lie I⁰ ∩ t^n 𝔤[[t]]`.
See more: frenkel-gaitsgory-local-geometric-langlands, §5.2, p. 48, unnumbered.
Catalogue: rt-def-i-integrable-i-0-integrable-representations-subcategories-cr. -/
structure ProAlgebraicDatum (k : Type u) (L : Type v) [Field k] [LieRing L] [LieAlgebra k L] where
  charZero : CharZero k
  /-- `Lie K⁰`. -/ nil : LieSubalgebra k L
  /-- `Lie K_red`. -/ levi : LieSubalgebra k L
  disjoint_nil_levi : Disjoint nil levi
  levi_normalizes : ∀ x ∈ levi, ∀ y ∈ nil, ⁅x, y⁆ ∈ nil
  finiteDimensional_levi : FiniteDimensional k levi
  /-- `Lie K_red` is reductive. -/
  radical_levi_le : LieAlgebra.radical k levi ≤ LieAlgebra.center k levi
  /-- `𝔥`, the image of the splitting `𝔥 → Lie K`. -/ torus : LieSubalgebra k L
  torus_le : torus ≤ levi
  isLieAbelian_torus : IsLieAbelian torus
  isCartanSubalgebra_torus : (LieSubalgebra.ofLe torus_le).IsCartanSubalgebra
  /-- The integral weights. -/ weights : Submodule ℤ (Module.Dual k torus)
  /-- The integral weights are the lattice spanned by a basis of `𝔥*`. -/
  exists_basis_weights : ∃ s : Set (Module.Dual k torus), LinearIndepOn k id s ∧
    Submodule.span k s = ⊤ ∧ Submodule.span ℤ s = weights
  /-- The coroots take integral values on the integral weights. -/
  coroot_integral {h e f : L} (hh : h ∈ torus) (t : IsSl2Triple h e f) (he : e ∈ levi)
    (hf : f ∈ levi) (he' : ∀ x ∈ torus, ∃ c : k, ⁅x, e⁆ = c • e)
    (hf' : ∀ x ∈ torus, ∃ c : k, ⁅x, f⁆ = c • f) : ∀ μ ∈ weights, ∃ n : ℤ, μ ⟨h, hh⟩ = n
  /-- The topology of `Lie K⁰`: the ideals `Lie K⁰_n`. -/ congruence : ProfiniteStructure k nil ℕ
  lie_mem_congruence (n : ℕ) (x : L) (hx : x ∈ levi) : ∀ y ∈ congruence.ideal n,
    (⟨⁅x, (y : L)⁆, levi_normalizes x hx y y.2⟩ : nil) ∈ congruence.ideal n
  /-- `K⁰/K⁰_n` is unipotent. -/
  nilpotent (n : ℕ) : ∃ m, LieModule.lowerCentralSeries k nil nil m ≤ congruence.ideal n
  /-- `𝔥` acts on `Lie K_red` with integral weights. -/
  levi_le : levi.toSubmodule ≤
    ⨆ μ ∈ weights, ⨅ x : torus, (LieAlgebra.ad k L x).eigenspace (μ x)
  /-- `𝔥` acts on `Lie K⁰/Lie K⁰_n` with integral weights. -/
  nil_le (n : ℕ) : nil.toSubmodule ≤
    (⨆ μ ∈ weights, ⨅ x : torus, (LieAlgebra.ad k L x).eigenspace (μ x)) ⊔
      (congruence.ideal n).toSubmodule.map nil.toSubmodule.subtype

namespace ProAlgebraicDatum

variable {k : Type u} {L : Type v} [Field k] [LieRing L] [LieAlgebra k L]
  (K : ProAlgebraicDatum k L) {V : Type w} [AddCommGroup V] [Module k V]

/-- The Lie data of a pro-unipotent group with Lie algebra `n`: there is no Levi part. -/
def _root_.ComplementaryLemmas.unipotentDatum (h : CharZero k) (n : LieSubalgebra k L)
    (P : ProfiniteStructure k n ℕ)
    (hP : ∀ i, ∃ m, LieModule.lowerCentralSeries k n n m ≤ P.ideal i) : ProAlgebraicDatum k L :=
  have hbot (x : (⊥ : LieSubalgebra k L)) : x = 0 := Subtype.ext ((LieSubalgebra.mem_bot _).1 x.2)
  have : Subsingleton (⊥ : LieSubalgebra k L) := ⟨fun x y ↦ (hbot x).trans (hbot y).symm⟩
  have had : (⊤ : Submodule k L) ≤ ⨆ μ ∈ (⊥ : Submodule ℤ (Module.Dual k (⊥ : LieSubalgebra k L))),
      ⨅ x : (⊥ : LieSubalgebra k L), (LieAlgebra.ad k L x).eigenspace (μ x) :=
    le_iSup₂_of_le 0 (zero_mem _) <| le_iInf fun x y _ ↦ by
      rw [hbot x, Module.End.mem_eigenspace_iff]
      simp
  { charZero := h
    nil := n
    levi := ⊥
    disjoint_nil_levi := disjoint_bot_right
    levi_normalizes := fun x hx y hy ↦ by
      rw [(LieSubalgebra.mem_bot x).1 hx, zero_lie]; exact zero_mem _
    finiteDimensional_levi := inferInstance
    radical_levi_le := fun x _ ↦ by rw [hbot x]; exact zero_mem _
    torus := ⊥
    torus_le := le_rfl
    isLieAbelian_torus := ⟨fun x y ↦ Subsingleton.elim _ _⟩
    isCartanSubalgebra_torus := by
      rw [show LieSubalgebra.ofLe (le_refl (⊥ : LieSubalgebra k L)) = ⊤ from
        SetLike.ext fun x ↦ by simp [hbot x]]
      infer_instance
    weights := ⊥
    exists_basis_weights := ⟨∅, linearIndepOn_empty k id, Subsingleton.elim _ _,
      Submodule.span_empty⟩
    coroot_integral := fun _ _ _ _ _ _ μ hμ ↦ ⟨0, by rw [(Submodule.mem_bot ℤ).1 hμ]; simp⟩
    congruence := P
    lie_mem_congruence := fun n x hx y _ ↦ by
      obtain rfl : x = 0 := (LieSubalgebra.mem_bot x).1 hx
      simp only [zero_lie]
      exact zero_mem _
    nilpotent := hP
    levi_le := le_top.trans had
    nil_le := fun n ↦ (le_top.trans had).trans le_sup_left }

/-- The pro-unipotent radical `K⁰` of `K` (`I⁰ = I'` for `I`): `Lie K⁰` with trivial Levi part.
See more: frenkel-gaitsgory-local-geometric-langlands, §5.2, p. 48, unnumbered.
Catalogue: rt-def-i-integrable-i-0-integrable-representations-subcategories-cr. -/
def unipotentPart : ProAlgebraicDatum k L :=
  ComplementaryLemmas.unipotentDatum K.charZero K.nil K.congruence K.nilpotent

/-- `n` acts locally nilpotently: each `v` is killed by all products of `N` elements of `n`.
See more: frenkel-gaitsgory-local-geometric-langlands, §5.2, p. 48, unnumbered.
Catalogue: rt-def-i-integrable-i-0-integrable-representations-subcategories-cr. -/
def IsLocallyNilpotentOn (n : LieSubalgebra k L) (ρ : L →ₗ⁅k⁆ Module.End k V) : Prop :=
  ∀ v : V, ∃ N : ℕ, ∀ x : Fin N → n, (List.ofFn fun i => ρ (x i)).prod v = 0

/-- `l` acts locally finitely: each `v` lies in a finite-dimensional `l`-stable subspace.
See more: frenkel-gaitsgory-local-geometric-langlands, §5.2, p. 48, unnumbered.
Catalogue: rt-def-i-integrable-i-0-integrable-representations-subcategories-cr. -/
def IsLocallyFiniteOn (l : LieSubalgebra k L) (ρ : L →ₗ⁅k⁆ Module.End k V) : Prop :=
  ∀ v : V, ∃ W : Submodule k V, v ∈ W ∧ FiniteDimensional k W ∧ ∀ x ∈ l, ∀ w ∈ W, ρ x w ∈ W

/-- `ρ` is smooth for the topology of `K`: each `v` is killed by some `Lie K⁰_n` (for `I`:
`t^n 𝔤[[t]] ∩ Lie I⁰`; the objects of FG's `ĝ_κ-mod` are such).
See more: frenkel-gaitsgory-local-geometric-langlands, §5.2, p. 48, unnumbered.
Catalogue: rt-def-i-monodromic-representations-category-mod-i-m. -/
def IsSmooth (ρ : L →ₗ⁅k⁆ Module.End k V) : Prop :=
  ∀ v : V, ∃ n : ℕ, ∀ x ∈ K.congruence.ideal n, ρ x v = 0

/-- The action of `Lie K` through `ρ` integrates to an action of `K`: `ρ` is smooth, `Lie K⁰` acts
locally nilpotently, `Lie K_red` locally finitely, and `𝔥` semisimply with integral weights (`V` is
spanned by `𝔥`-weight vectors of integral weight).
See more: frenkel-gaitsgory-local-geometric-langlands, §5.2, p. 48, unnumbered.
Catalogue: rt-def-i-integrable-i-0-integrable-representations-subcategories-cr. -/
def IsIntegrable (ρ : L →ₗ⁅k⁆ Module.End k V) : Prop :=
  K.IsSmooth ρ ∧ IsLocallyNilpotentOn K.nil ρ ∧ IsLocallyFiniteOn K.levi ρ ∧
    ⨆ μ ∈ K.weights, ⨅ x : K.torus, (ρ x).eigenspace (μ x) = ⊤

/-- `ρ` is `K`-monodromic: as `IsIntegrable`, but `𝔥` acts locally finitely with integral
generalized eigenvalues (`V` is spanned by generalized weight vectors of integral weight).
See more: frenkel-gaitsgory-local-geometric-langlands, §5.2, p. 48, unnumbered.
Catalogue: rt-def-i-monodromic-representations-category-mod-i-m. -/
def IsMonodromic (ρ : L →ₗ⁅k⁆ Module.End k V) : Prop :=
  K.IsSmooth ρ ∧ IsLocallyNilpotentOn K.nil ρ ∧ IsLocallyFiniteOn K.levi ρ ∧
    ⨆ μ ∈ K.weights, ⨅ x : K.torus, (ρ x).maxGenEigenspace (μ x) = ⊤

end ProAlgebraicDatum
end LieAlgebra

namespace ComplementaryLemmas

open scoped TensorProduct

section

variable {k : Type*} [CommRing k] {C : Type*} [Category C] [Preadditive C] [Linear k C]

/-- A family of objects of `C` over `Spec R` is an object `X` of `C` on which the ring `R` acts
(`a`). The map `f : X ⟶ Y` exhibits the family `Y` over `Spec S` as the pullback of the family `X`
over `Spec R` along `φ : R → S`: it is `φ`-semilinear, and every `φ`-semilinear map from `X` to a
family over `Spec S` factors through `f` by exactly one `S`-linear map.
See more: frenkel-gaitsgory-local-geometric-langlands, §19.4-19.5, pp. 114-115.
Catalogue: rt-def-i-equivariant-i-0-equivariant-subcategories-category-c-haris. -/
structure IsFamilyPullback {R S : Type*} [CommRing R] [Algebra k R] [CommRing S] [Algebra k S]
    (φ : R →ₐ[k] S) {X Y : C} (a : R →ₐ[k] End X) (b : S →ₐ[k] End Y) (f : X ⟶ Y) : Prop where
  comm (r : R) : a r ≫ f = f ≫ b (φ r)
  existsUnique {Z : C} (c : S →ₐ[k] End Z) (g : X ⟶ Z) (hg : ∀ r, a r ≫ g = g ≫ c (φ r)) :
    ∃! h : Y ⟶ Z, (∀ s, b s ≫ h = h ≫ c s) ∧ f ≫ h = g

/-- A `k`-linear functor on the endomorphisms of an object, as a homomorphism of algebras. -/
def mapEndAlgHom (F : C ⥤ C) [F.Additive] [F.Linear k] (X : C) : End X →ₐ[k] End (F.obj X) :=
  AlgHom.ofLinearMap (F.mapLinearMap k) (F.map_id X) fun f g ↦ F.map_comp g f

end

variable (k A : Type*) [CommRing k] [CommRing A] [HopfAlgebra k A]

/-- The functions on the first infinitesimal neighbourhood `H⁽¹⁾` of `1` in `H = Spec A`.
See more: frenkel-gaitsgory-local-geometric-langlands, §20.4, p. 123.
Catalogue: rt-def-i-equivariant-i-0-equivariant-subcategories-category-c-haris. -/
abbrev NbhdFunctions : Type _ := A ⧸ RingHom.ker (Bialgebra.counitAlgHom k A) ^ 2

/-- A weak action of the affine group scheme `H = Spec A` on a `k`-linear category `C`: a functor
`act*` from `C` to the families of objects of `C` over `H`, with the unit and the associativity
constraint. Here `obj X` is `act*(X)` as an object of `C`, `smul` the action of the functions on `H`
on it; `ε` identifies `X` with the pullback of `act*(X)` to `1 ∈ H`, and `δ` identifies
`act*(act*(X))` with the pullback of `act*(X)` along the multiplication `H × H → H`. The two are
compatible: `act*` is a comonad on `C`.
See more: frenkel-gaitsgory-local-geometric-langlands, §20.1, pp. 120-121.
Catalogue: rt-def-i-equivariant-i-0-equivariant-subcategories-category-c-haris. -/
structure WeakCategoryAction (C : Type*) [Category C] [Preadditive C] [Linear k C] extends
    Comonad C where
  [additive : toFunctor.Additive]
  [linear : toFunctor.Linear k]
  /-- The action of the functions on `H` on `act*(X)`. -/ smul (X : C) : A →ₐ[k] End (obj X)
  smul_natural {X Y : C} (f : X ⟶ Y) (r : A) : smul X r ≫ map f = map f ≫ smul Y r
  unit (X : C) : IsFamilyPullback (Bialgebra.counitAlgHom k A) (smul X) (Algebra.ofId k (End X))
    (ε.app X)
  mult (X : C) : IsFamilyPullback (Bialgebra.comulAlgHom k A) (smul X)
    (Algebra.TensorProduct.lift ((mapEndAlgHom toFunctor (obj X)).comp (smul X)) (smul (obj X))
      fun r s ↦ smul_natural (smul X r) s) (δ.app X)

section

variable {k A : Type*} [CommRing k] [CommRing A] [HopfAlgebra k A] {C : Type*} [Category C]
  [Preadditive C] [Linear k C] (w : WeakCategoryAction k A C)

instance : w.toFunctor.Additive := w.additive

instance : w.toFunctor.Linear k := w.linear

end

end ComplementaryLemmas

namespace CategoryTheory

open ComplementaryLemmas WithConv

/-- A Harish-Chandra action (an infinitesimally trivial action) of the affine group scheme
`H = Spec A` on a `k`-linear category `C`: a weak action with functorial isomorphisms
`act*(X)|_{H⁽¹⁾} ≅ p*(X)|_{H⁽¹⁾}` over the first infinitesimal neighbourhood `H⁽¹⁾` of `1`.
The isomorphism is given by the maps to families `Y` over `H⁽¹⁾` (`χ` is the action of the functions
on `H⁽¹⁾` on `Y`): such maps from `p*(X)|_{H⁽¹⁾}` are the maps `X ⟶ Y`, and those from
`act*(X)|_{H⁽¹⁾}` are the semilinear maps `act*(X) ⟶ Y`. At `1 ∈ H` it is the unit constraint, and
it is compatible with the conjugation `Ad : H × H⁽¹⁾ → H⁽¹⁾`: where `h' h = h h₁`, the
trivialisations at `h'` and at `h₁` agree.
See more: frenkel-gaitsgory-local-geometric-langlands, §20.4, p. 123.
Catalogue: rt-def-i-equivariant-i-0-equivariant-subcategories-category-c-haris. -/
structure HarishChandraAction (k A : Type*) [CommRing k] [CommRing A] [HopfAlgebra k A]
    (C : Type*) [Category C] [Preadditive C] [Linear k C] extends WeakCategoryAction k A C where
  /-- The trivialisation over `H⁽¹⁾`. -/
  triv (X : C) {Y : C} (χ : NbhdFunctions k A →ₐ[k] End Y) :
    (X ⟶ Y) ≃ {g : obj X ⟶ Y // ∀ r, smul X r ≫ g = g ≫ χ (Ideal.Quotient.mk _ r)}
  triv_comp_left {X X' Y : C} (χ : NbhdFunctions k A →ₐ[k] End Y) (f : X ⟶ X') (g : X' ⟶ Y) :
    (triv X χ (f ≫ g)).1 = map f ≫ (triv X' χ g).1
  triv_comp_right {X Y Y' : C} (χ : NbhdFunctions k A →ₐ[k] End Y)
    (χ' : NbhdFunctions k A →ₐ[k] End Y') (f : X ⟶ Y) (g : Y ⟶ Y')
    (hg : ∀ r, χ r ≫ g = g ≫ χ' r) : (triv X χ' (f ≫ g)).1 = (triv X χ f).1 ≫ g
  /-- At `1 ∈ H` the trivialisation is the unit constraint. -/
  triv_unit {X Y : C} (χ : NbhdFunctions k A →ₐ[k] End Y)
    (hχ : ∀ r : A, χ (Ideal.Quotient.mk _ r) = algebraMap k (End Y) (Coalgebra.counit r))
    (f : X ⟶ Y) : (triv X χ f).1 = ε.app X ≫ f
  /-- The trivialisation is compatible with the conjugation. -/
  triv_conj {X Y : C} (χ : NbhdFunctions k A →ₐ[k] End Y)
    (χ' : NbhdFunctions k A →ₐ[k] End (obj Y))
    (h : toConv (((mapEndAlgHom toFunctor Y).comp χ).comp (Ideal.Quotient.mkₐ k _)).toLinearMap *
        toConv (smul Y).toLinearMap =
      toConv (smul Y).toLinearMap * toConv (χ'.comp (Ideal.Quotient.mkₐ k _)).toLinearMap)
    (f : X ⟶ Y) : δ.app X ≫ map (triv X χ f).1 = δ.app X ≫ (triv (obj X) χ' (map f)).1

/-- An exhaustive increasing filtration `0 = F₀ ⊆ F₁ ⊆ ⋯ ⊆ X` (jointly epimorphic) whose
subquotients `F_{n+1}/F_n` (given with their short exact sequences) lie in `P`.
See more: frenkel-gaitsgory-local-geometric-langlands, §5.2, p. 49, unnumbered.
Catalogue: rt-def-i-monodromic-category-c-i-m-category-c-harish-chandra-action. -/
structure ObjectProperty.Filtration {C : Type*} [Category C] [HasZeroMorphisms C]
    (P : ObjectProperty C) (X : C) where
  /-- `F_n`. -/ obj : ℕ → C
  ι (n : ℕ) : obj n ⟶ X
  mono_ι (n : ℕ) : Mono (ι n)
  step (n : ℕ) : obj n ⟶ obj (n + 1)
  step_ι (n : ℕ) : step n ≫ ι (n + 1) = ι n
  isZero_obj_zero : IsZero (obj 0)
  exhaustive {Y : C} (f g : X ⟶ Y) : (∀ n, ι n ≫ f = ι n ≫ g) → f = g
  /-- `F_{n+1}/F_n`. -/ quot (n : ℕ) : C
  π (n : ℕ) : obj (n + 1) ⟶ quot n
  step_π (n : ℕ) : step n ≫ π n = 0
  shortExact (n : ℕ) : (ShortComplex.mk (step n) (π n) (step_π n)).ShortExact
  mem_quot (n : ℕ) : P (quot n)

namespace HarishChandraAction

variable {k A : Type*} [CommRing k] [CommRing A] [HopfAlgebra k A]

section

variable {C : Type*} [Category C] [Preadditive C] [Linear k C] (a : HarishChandraAction k A C)

/-- A weakly equivariant object `X` (a coalgebra over the comonad `act*`: the map `X ⟶ act*(X)` is
the inverse of `act*(X) ≅ p*(X)` on the constant families) is strongly equivariant if its
isomorphism `act*(X) ≅ p*(X)` restricts to the trivialisation over `H⁽¹⁾`.
See more: frenkel-gaitsgory-local-geometric-langlands, §20.4, p. 123.
Catalogue: rt-def-i-equivariant-i-0-equivariant-subcategories-category-c-haris. -/
def IsStronglyEquivariant (X : a.toComonad.Coalgebra) : Prop :=
  ∀ ⦃Y : C⦄ (χ : NbhdFunctions k A →ₐ[k] End Y) (f : X.A ⟶ Y), X.a ≫ (a.triv X.A χ f).1 = f

/-- `C^H`: the objects of `C` that carry a strongly `H`-equivariant structure (one structure at
most, if `H` is connected and `k` a field of characteristic `0`: then `C^H` is a full subcategory of
`C`). For `H = I` and `H = I⁰` these are `C^I` and `C^{I⁰}`.
See more: frenkel-gaitsgory-local-geometric-langlands, §5.2, p. 48-49, unnumbered.
Catalogue: rt-def-i-equivariant-i-0-equivariant-subcategories-category-c-haris. -/
def equivariant : ObjectProperty C := fun X =>
  ∃ M : a.toComonad.Coalgebra, a.IsStronglyEquivariant M ∧ Nonempty (M.A ≅ X)

/-- `C^{H,m}`: the objects admitting a filtration with subquotients in `C^H`. `C` has a zero object
(FG's `C` is abelian), for the filtrations start at `F₀ = 0`; so `C^H ⊆ C^{H,m}` (`0 ⊂ X = X = ⋯`).
See more: frenkel-gaitsgory-local-geometric-langlands, §5.2, p. 49, unnumbered.
Catalogue: rt-def-i-monodromic-category-c-i-m-category-c-harish-chandra-action. -/
def monodromic [HasZeroObject C] : ObjectProperty C :=
  fun X => Nonempty (a.equivariant.Filtration X)

end

/-- `D(C)^{H,m}`: the complexes all of whose cohomologies lie in `C^{H,m}`.
See more: frenkel-gaitsgory-local-geometric-langlands, §5.2, p. 49, unnumbered.
Catalogue: rt-def-i-monodromic-category-c-i-m-category-c-harish-chandra-action. -/
def monodromicDerived {C : Type*} [Category C] [Abelian C] [Linear k C] [HasDerivedCategory.{t} C]
    (a : HarishChandraAction k A C) : ObjectProperty (DerivedCategory C) :=
  fun X => ∀ n : ℤ, a.monodromic ((DerivedCategory.homologyFunctor C n).obj X)

end HarishChandraAction
end CategoryTheory

namespace ModuleCat

open CategoryTheory LieAlgebra

variable {k : Type u} {L : Type v} [Field k] [LieRing L] [LieAlgebra k L] {U : Type s} [Ring U]
  [Algebra k U] (j : L →ₗ⁅k⁆ U) (K : ProAlgebraicDatum k L)

/-- The action of `ĝ_κ` on a module `M` over its enveloping algebra `U`: `x` acts by `j x`.
See more: frenkel-gaitsgory-local-geometric-langlands, §5.2, p. 48, unnumbered.
Catalogue: rt-def-i-integrable-i-0-integrable-representations-subcategories-cr. -/
def _root_.ComplementaryLemmas.lieAct (M : ModuleCat.{w} U) :
    L →ₗ⁅k⁆ Module.End k ((restrictScalars (algebraMap k U)).obj M) where
  toFun := fun x =>
    { toFun := fun m => (j x • (show M from m) : M)
      map_add' := fun m m' => smul_add (j x) (show M from m) m'
      map_smul' := fun c m => show j x • algebraMap k U c • (show M from m) =
          algebraMap k U c • j x • (show M from m) by
        rw [← mul_smul, ← mul_smul, Algebra.commutes] }
  map_add' := fun x y => LinearMap.ext fun m => show j (x + y) • (show M from m) =
      j x • (show M from m) + j y • (show M from m) by rw [map_add, add_smul]
  map_smul' := fun c x => LinearMap.ext fun m => show j (c • x) • (show M from m) =
      algebraMap k U c • j x • (show M from m) by
    rw [show j (c • x) = c • j x from map_smul j c x, Algebra.smul_def, mul_smul]
  map_lie' := fun {x y} => LinearMap.ext fun m => show j ⁅x, y⁆ • (show M from m) =
      j x • j y • (show M from m) - j y • j x • (show M from m) by
    rw [LieHom.map_lie, LieRing.of_associative_ring_bracket, sub_smul, mul_smul, mul_smul]

/-- `ĝ_κ-mod^K`, the `(ĝ_κ, K)` Harish-Chandra modules: the modules on which the action of `Lie K`
integrates to `K`, no condition on the centre (`ĝ_c-mod^{G[[t]]}`, `ĝ_κ-mod^I`, `ĝ_κ-mod^{I⁰}`).
See more: frenkel-langlands-loop-groups, §10.3.4, unnumbered, p. 323.
See more: frenkel-gaitsgory-local-geometric-langlands, §5.2, p. 48, unnumbered.
Catalogue: rt-def-category-c-mod-g-t-harish-chandra-modules. -/
def harishChandra : ObjectProperty (ModuleCat.{w} U) :=
  fun M => K.IsIntegrable (ComplementaryLemmas.lieAct j M)

/-- The category `ĝ_κ-mod^K`.
See more: frenkel-langlands-loop-groups, §10.3.4, unnumbered, p. 323.
Catalogue: rt-def-category-c-mod-g-t-harish-chandra-modules. -/
abbrev HarishChandra : Type _ := (harishChandra.{w} j K).FullSubcategory

/-- `M` is smooth for the topology of `K` (`ĝ_κ-mod` consists of the smooth `U`-modules).
See more: frenkel-gaitsgory-local-geometric-langlands, §5.2, p. 48, unnumbered.
Catalogue: rt-def-i-monodromic-representations-category-mod-i-m. -/
def smooth : ObjectProperty (ModuleCat.{w} U) :=
  fun M => K.IsSmooth (ComplementaryLemmas.lieAct j M)

/-- `ĝ_κ-mod`: the full subcategory of `ModuleCat U` of the modules smooth for the topology of `K`.
See more: frenkel-gaitsgory-local-geometric-langlands, §5.2, p. 48, unnumbered.
Catalogue: rt-def-i-monodromic-representations-category-mod-i-m. -/
abbrev Smooth : Type _ := (smooth.{w} j K).FullSubcategory

instance : (smooth.{w} j K).IsClosedUnderSubobjects where
  prop_of_mono f _ hY m := by
    obtain ⟨n, hn⟩ := hY (f.hom m)
    exact ⟨n, fun x hx => (ModuleCat.mono_iff_injective f).1 inferInstance <|
      ((f.hom.map_smul (j x) m).trans (hn x hx)).trans (map_zero f.hom).symm⟩

instance : (smooth.{w} j K).IsClosedUnderQuotients where
  prop_of_epi f _ hX m := by
    obtain ⟨m, rfl⟩ := (ModuleCat.epi_iff_surjective f).1 inferInstance m
    obtain ⟨n, hn⟩ := hX m
    exact ⟨n, fun x hx => (f.hom.map_smul (j x) m).symm.trans
      ((congrArg f.hom (hn x hx)).trans (map_zero f.hom))⟩

instance : (smooth.{w} j K).IsClosedUnderFiniteProducts where
  isClosedUnderLimitsOfShape J _ := ⟨fun M ⟨p⟩ m => by
    choose n hn using fun i => p.prop_diag_obj i ((p.π.app i).hom m)
    cases nonempty_fintype J
    refine ⟨Finset.univ.sup fun i : J => n ⟨i⟩, fun x hx => ?_⟩
    refine Concrete.isLimit_ext _ p.isLimit _ _ fun i => ?_
    have h := hn i x (K.congruence.antitone (Finset.le_sup (f := fun i : J => n ⟨i⟩)
      (Finset.mem_univ i.as)) hx)
    exact (((p.π.app i).hom.map_smul (j x) m).trans h).trans (map_zero (p.π.app i).hom).symm⟩

instance : (smooth.{w} j K).ContainsZero where
  exists_zero := ⟨of U PUnit, isZero_of_subsingleton _, fun _ => ⟨0, fun _ _ => rfl⟩⟩

/-- `ĝ_c-mod_χ^K`: smooth `(ĝ_c, K)` Harish-Chandra modules on which `Z` (`Z_c(ĝ) ≅ Fun Op`, the
centre of the smooth category, acting through `ζ`) acts by the character `χ` (`K = I`;
`ĝ_c-mod_χ^{I'}` is `K = I.unipotentPart`).
See more: frenkel-langlands-loop-groups, §10.4.2, unnumbered, p. 344.
Catalogue: rt-def-category-c-mod-i-harish-chandra-modules. -/
def harishChandraAt {Z : Type*} [CommRing Z] [Algebra k Z]
    (ζ : Z →+* CatCenter (Smooth.{w} j K)) (χ : Z →ₐ[k] k) : ObjectProperty (Smooth.{w} j K) :=
  fun M => CatCenter.IsOverPoint ζ χ M ∧ harishChandra j K M.obj

/-- `ĝ_c-mod_reg^K`: smooth `(ĝ_c, K)` Harish-Chandra modules on which the ideal `J` of `Z` (the
source's `J = ker(Z(ĝ) → Fun Op(D))`, `Z` acting on the smooth category through `ζ`) acts by `0`.
See more: frenkel-langlands-loop-groups, §10.3.3, unnumbered, p. 321.
Catalogue: rt-def-g-t-equivariant-regular-block-c-modreg-g-t. -/
def regularBlock {Z : Type*} [CommRing Z] (ζ : Z →+* CatCenter (Smooth.{w} j K)) (J : Ideal Z) :
    ObjectProperty (Smooth.{w} j K) :=
  fun M => CatCenter.IsOverClosed ζ J M ∧ harishChandra j K M.obj

/-- `M` is `K`-monodromic (Frenkel): an increasing exhaustive filtration by submodules, `F₀ = 0`,
with `K`-equivariant consecutive quotients.
See more: frenkel-langlands-loop-groups, §10.4.3, unnumbered, p. 345.
Catalogue: rt-def-monodromic-module. -/
def IsMonodromicModule (M : ModuleCat.{w} U) : Prop :=
  ∃ F : ℕ →o Submodule U M, F 0 = ⊥ ∧ ⨆ n, F n = ⊤ ∧
    ∀ n, harishChandra j K (of U (F (n + 1) ⧸ (F n).comap (F (n + 1)).subtype))

/-- `ĝ_κ-mod^{K,m}`: `Lie K⁰` locally nilpotent, `𝔥` locally finite with integral generalized
eigenvalues.
See more: frenkel-gaitsgory-local-geometric-langlands, §5.2, p. 48, unnumbered.
Catalogue: rt-def-i-monodromic-representations-category-mod-i-m. -/
def monodromic : ObjectProperty (ModuleCat.{w} U) :=
  fun M => K.IsMonodromic (ComplementaryLemmas.lieAct j M)

end ModuleCat
