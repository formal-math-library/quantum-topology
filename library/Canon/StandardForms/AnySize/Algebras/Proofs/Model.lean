import Canon.StandardForms.AnySize.Algebras.Proofs.ChainGlue
import Canon.StandardForms.AnySize.Algebras.Proofs.ChainGlueObj
import Canon.CobordismGeneral.Algebras.Proofs.Completion
import Canon.StandardForms.AnySize.Algebras.Proofs.FamilyExtension
import Canon.StandardForms.AnySize.Algebras.Proofs.FamilySegalMap
import Canon.StandardForms.AnySize.Algebras.Proofs.SegalNerve
import Canon.StandardForms.AnySize.Algebras.Proofs.VertexLift

/-!
# The model of algebras, bimodules and maps of bimodules

The families of chains of bimodules satisfy the Segal hypotheses: every tuple of chains
extends to a family, over one label a family is its chain, and the gluing of chains passes to
families along that fully faithful functor, which commutes with restriction.  The nerve of the
families is the model, and it has a completion.

## Main definitions and results

* `StandardForms.AnySize.Algebras.moritaModel k`: the nerve of the families of chains.
* `StandardForms.AnySize.Algebras.isSegalCategories_familyFunctor`: the Segal hypotheses.
* `StandardForms.AnySize.Algebras.exists_completion_moritaModel`: the completion.
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat

noncomputable section

namespace StandardForms.AnySize.Algebras

open CobordismGeneral.Algebras

variable (k : Type u) [Field k]

/-- The model: the nerves of the groupoids of chains of maps of families of chains of
bimodules. -/
abbrev moritaModel : SegalGamma ⥤ NUpleSimplicialSpace.{u + 1} 2 :=
  gammaDoubleNerve (familyFunctor k)

/-- Maps of chains that agree up to equalities of their ends agree on vectors. -/
theorem app_coe_of_heq {k : Type u} [Field k] {p : ℕ} {C C' D D' : Chain k p} (hC : C = C')
    (hD : D = D') {f : C ⟶ D} {g : C' ⟶ D'} (h : HEq f g) {i j : Fin (p + 1)} (hij : i ≤ j)
    (x : C.car i j hij) (x' : C'.car i j hij) (hx : vec x = vec x') :
    vec (Chain.Hom.app f hij x) = vec (Chain.Hom.app g hij x') := by
  subst hC hD
  rw [eq_of_heq h, vec_injective hx]

/-- Restriction of chains to the first `a` of `a + b` steps. -/
abbrev chainHead (a b : ℕ) : Chain k (a + b) ⥤ Chain k a :=
  Chain.restrict (SimplexCategory.subinterval (n := a + b) 0 a (by omega)).toOrderHom

/-- Restriction of chains to the last `b` of `a + b` steps. -/
abbrev chainTail (a b : ℕ) : Chain k (a + b) ⥤ Chain k b :=
  Chain.restrict (SimplexCategory.subinterval (n := a + b) a b le_rfl).toOrderHom

/-- The vertex `i` of a chain. -/
abbrev chainVertexAt {p : ℕ} (i : Fin (p + 1)) : Chain k p ⥤ Chain k 0 :=
  Chain.restrict (SimplexCategory.const ⦋0⦌ ⦋p⦌ i).toOrderHom

variable {C D : Type (u + 1)} [Category.{u + 1} C] [Category.{u + 1} D]

/-- A functor takes maps that agree up to equalities of their ends to such maps. -/
theorem heq_map (F : C ⥤ D) {x y x' y' : C} (hx : x = x') (hy : y = y') {f : x ⟶ y} {g : x' ⟶ y'}
    (h : HEq f g) : HEq (F.map f) (F.map g) := by
  subst hx hy
  rw [eq_of_heq h]

/-- Composites of maps that agree up to equalities of their ends agree in the same way. -/
theorem heq_comp {x y z x' y' z' : C} (hx : x = x') (hy : y = y') (hz : z = z')
    {f : x ⟶ y} {g : y ⟶ z} {f' : x' ⟶ y'} {g' : y' ⟶ z'} (hf : HEq f f') (hg : HEq g g') :
    HEq (f ≫ g) (f' ≫ g') := by
  subst hx hy hz
  rw [eq_of_heq hf, eq_of_heq hg]

/-- Equal functors send a map to maps that agree up to equalities of their ends. -/
theorem heq_map_of_eq {F G : C ⥤ D} (h : F = G) {x y : C} (f : x ⟶ y) :
    HEq (F.map f) (G.map f) := by
  subst h
  rfl

/-- The junction of a chain is a vertex of both parts. -/
theorem chainJunction (a b : ℕ) :
    chainHead k a b ⋙ chainVertexAt k (Fin.last a) =
      chainTail k a b ⋙ chainVertexAt k (0 : Fin (b + 1)) := by
  have key : ∀ {p q r : ℕ} (θ : Fin (q + 1) →o Fin (p + 1)) (θ' : Fin (r + 1) →o Fin (q + 1)),
      Chain.restrict (k := k) θ ⋙ Chain.restrict θ' = Chain.restrict (θ.comp θ') :=
    fun _ _ => rfl
  refine (key _ _).trans (Eq.trans (congrArg Chain.restrict ?_) (key _ _).symm)
  ext i
  simp [SimplexCategory.subinterval]
  exact (Nat.zero_add a).symm

/-- A faithful functor reflects equality of maps up to equalities of their ends. -/
theorem heq_of_map (F : C ⥤ D) [F.Faithful] {x y x' y' : C} (hx : x = x') (hy : y = y')
    {f : x ⟶ y} {g : x' ⟶ y'} (h : HEq (F.map f) (F.map g)) : HEq f g := by
  subst hx hy
  exact heq_of_eq (F.map_injective (eq_of_heq h))

/-- The chain at the only label. -/
abbrev onlyChain (p : ℕ) : Family k 1 p ⥤ Chain k p :=
  Family.evalAt k (Labels.single (0 : Fin 1))

/-- The junction is a vertex of both parts. -/
theorem familyJunction (a b : ℕ) (x : Family k 1 (a + b)) :
    (vertexPull ((familyFunctor k).obj (1 : ℕ)) a (Fin.last a)).obj
        ((headFunctor (familyFunctor k) (1 : ℕ) a b).obj x) =
      (vertexPull ((familyFunctor k).obj (1 : ℕ)) b 0).obj
        ((tailFunctor (familyFunctor k) (1 : ℕ) a b).obj x) := by
  change (Family.pull _ id rfl).obj ((Family.pull _ id rfl).obj x) = _
  have h : ((SimplexCategory.subinterval (n := a + b) 0 a (by omega)).toOrderHom.comp
      (SimplexCategory.const ⦋0⦌ ⦋a⦌ (Fin.last a)).toOrderHom) =
      (SimplexCategory.subinterval (n := a + b) a b le_rfl).toOrderHom.comp
        (SimplexCategory.const ⦋0⦌ ⦋b⦌ 0).toOrderHom := by
    ext i
    simp [SimplexCategory.subinterval]
    exact (Nat.zero_add a).symm
  exact congrArg (fun θ => (Family.pull (m' := 1) θ id rfl).obj x) h

/-- The families of chains of bimodules satisfy the Segal hypotheses. -/
theorem isSegalCategories_familyFunctor :
    IsSegalCategories (familyFunctor k) where
  isGroupoid := isGroupoid_familyFunctor k
  exists_lift := liftsVertices_familyFunctor k (1 : ℕ)
  glue_faithful a b x y f g h₁ h₂ :=
    (onlyChain k (a + b)).map_injective (Chain.hom_ext_of_parts _ _
      (congrArg (onlyChain k a).map h₁) (congrArg (onlyChain k b).map h₂))
  glue_full a b x y f g h := by
    obtain ⟨u, hu₁, hu₂⟩ := Chain.exists_hom_of_parts ((onlyChain k a).map f)
      ((onlyChain k b).map g) fun w w' hw =>
        app_coe_of_heq (Functor.congr_obj (chainJunction k a b) _)
          (Functor.congr_obj (chainJunction k a b) _)
          (heq_map (onlyChain k 0) (familyJunction k a b x) (familyJunction k a b y) h)
          (le_refl 0) w w' hw
    refine ⟨(onlyChain k (a + b)).preimage u,
      (onlyChain k a).map_injective (Eq.trans ?_ hu₁),
        (onlyChain k b).map_injective (Eq.trans ?_ hu₂)⟩
    · exact congrArg (chainHead k a b).map ((onlyChain k (a + b)).map_preimage u)
    · exact congrArg (chainTail k a b).map ((onlyChain k (a + b)).map_preimage u)
  glue_essSurj a b x y φ := by
    obtain ⟨z, e₁, e₂, he⟩ := Chain.exists_glue ((onlyChain k a).obj x) ((onlyChain k b).obj y)
      ((onlyChain k 0).mapIso φ)
    obtain ⟨F, hF⟩ := exists_family_of_chains (m := 1) fun _ => z
    obtain ⟨e⟩ := hF 0
    let E₁ : (onlyChain k a).obj ((headFunctor (familyFunctor k) (1 : ℕ) a b).obj F) ≅
        (onlyChain k a).obj x := (chainHead k a b).mapIso e ≪≫ e₁
    let E₂ : (onlyChain k b).obj ((tailFunctor (familyFunctor k) (1 : ℕ) a b).obj F) ≅
        (onlyChain k b).obj y := (chainTail k a b).mapIso e ≪≫ e₂
    refine ⟨F, (onlyChain k a).preimageIso E₁, (onlyChain k b).preimageIso E₂,
      heq_of_map (onlyChain k 0) (familyJunction k a b F) rfl ?_⟩
    have h₁ : (onlyChain k 0).map ((vertexPull ((familyFunctor k).obj (1 : ℕ)) a (Fin.last a)).map
        ((onlyChain k a).preimageIso E₁).hom ≫ φ.hom) =
        (chainVertexAt k (Fin.last a)).map ((chainHead k a b).map e.hom) ≫
          (chainVertexAt k (Fin.last a)).map e₁.hom ≫ ((onlyChain k 0).mapIso φ).hom :=
      ((onlyChain k 0).map_comp _ _).trans ((congrArg (· ≫ ((onlyChain k 0).mapIso φ).hom)
        ((congrArg (chainVertexAt k (Fin.last a)).map ((onlyChain k a).map_preimage _)).trans
          ((chainVertexAt k (Fin.last a)).map_comp _ _))).trans (Category.assoc _ _ _))
    have h₂ : (onlyChain k 0).map ((vertexPull ((familyFunctor k).obj (1 : ℕ)) b 0).map
        ((onlyChain k b).preimageIso E₂).hom) =
        (chainVertexAt k (0 : Fin (b + 1))).map ((chainTail k a b).map e.hom) ≫
          (chainVertexAt k (0 : Fin (b + 1))).map e₂.hom :=
      (congrArg (chainVertexAt k (0 : Fin (b + 1))).map ((onlyChain k b).map_preimage _)).trans
        ((chainVertexAt k (0 : Fin (b + 1))).map_comp _ _)
    exact ((heq_of_eq h₁).trans (heq_comp
      (Functor.congr_obj (chainJunction k a b) _) (Functor.congr_obj (chainJunction k a b) _) rfl
      (heq_map_of_eq (chainJunction k a b) e.hom) he)).trans (heq_of_eq h₂).symm
  singletons m p := Family.isEquivalence_familyFunctor_singletons k m p
    fun C => exists_family_of_chains C

/-- The model has a value-by-value completion that is a symmetric monoidal complete 2-fold
Segal space. -/
theorem exists_completion_moritaModel :
    ∃ (C : SegalGamma ⥤ NUpleSimplicialSpace.{u + 1} 2) (i : moritaModel k ⟶ C),
      IsSymmetricMonoidalComplete C ∧ ∀ m, IsCompletion (i.app m) :=
  exists_isSymmetricMonoidalComplete_completion
    (isSegalCategories_familyFunctor k).isSymmetricMonoidal_gammaDoubleNerve

end StandardForms.AnySize.Algebras
