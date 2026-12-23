import Canon.TensorCat.VecG.Untwisted
import Canon.TensorCat.VecG.Sanity
import Canon.Lemmas.TensorCat.VecG.Simples

/-!
# Tests for the category `Vec_G`

For every commutative ring `k` and group `G`:

* `UntwistedVecG k G` is `TensorCat.VecG k 1`, with the same category, linear and monoidal
  structures;
* the associativity isomorphisms of `UntwistedVecG k G` are identity maps: the associator is
  the reassociation of triples of basis vectors and the unitors forget the basis vector of
  the unit object, with no scalars, and on coordinate vectors the associator only
  reassociates the coordinates. Among the categories `Vec_G^ω` of `TensorCat.VecG` this holds
  for the trivial cocycle alone, and it fails for an explicit cocycle on the group with two
  elements;
* the objects `δ_g`: `δ_g ⊗ δ_h ≅ δ_{gh}`, the unit object is `δ_1`, `Hom(δ_g, δ_h) = 0` for
  `g ≠ h`, `End(δ_g) = k`, the objects `δ_g` are pairwise non-isomorphic, and every object is
  the direct sum of the objects `δ_g` spanned by its basis vectors. Over a field the simple
  objects are the objects `δ_g` up to isomorphism, one for each `g`, and the number of their
  classes is the order of the group;
* the morphisms are the linear maps that preserve the grading, and over a field every
  finite-dimensional graded vector space is the graded space of an object;
* the description by modules over the algebra of functions on `G`: a function `f` acts on the
  coordinate space of an object, multiplying the basis vector `i` by the value of `f` at the
  degree of `i`; on `δ_g` it acts by `f g`, the homogeneous component of degree `g` is the
  space of vectors on which every `f` acts by `f g`, and the morphisms are the linear maps
  that commute with the action of every function;
* two objects are isomorphic exactly when they have the same graded dimensions, and the
  graded dimensions of a tensor product are given by convolution;
* for the trivial group every matrix is a morphism, for a nontrivial group there are two
  nonzero objects with no nonzero morphism between them, and for a group that is not
  commutative the tensor product is not commutative.

The sections `One` prove for `VecG k 1` what the tests then state for `UntwistedVecG k G`.
-/

namespace TensorCat.UntwistedVecGSanity

open CategoryTheory MonoidalCategory VecG

universe u v

/-! ### Statements for `VecG k 1` -/

section One

variable {k : Type u} [CommRing k] {G : Type v} [Group G]

theorem associator_hom_one (X Y Z : VecG k (1 : groupCohomology.mulCocycles₃ G kˣ)) :
    (α_ X Y Z).hom =
      mono (Equiv.prodAssoc X.ι Y.ι Z.ι) (degPreserving_prodAssoc X Y Z) fun _ => 1 :=
  associator_hom_eq X Y Z

theorem toLin_associator_hom_one (X Y Z : VecG k (1 : groupCohomology.mulCocycles₃ G kˣ))
    (v : (X.ι × Y.ι) × Z.ι → k) (i : X.ι) (j : Y.ι) (l : Z.ι) :
    VecGSanity.toLin (α_ X Y Z).hom v (i, j, l) = v ((i, j), l) := by
  have h : ∀ p : (X.ι × Y.ι) × Z.ι, v p * mat (α_ X Y Z).hom p (i, j, l) =
      if p = ((i, j), l) then v p else 0 := by
    rintro ⟨⟨a, b⟩, c⟩
    rw [mat_associator_hom]
    simp only [Prod.mk.injEq]
    by_cases h : a = i ∧ b = j ∧ c = l
    · rw [if_pos h, if_pos ⟨⟨h.1, h.2.1⟩, h.2.2⟩]
      exact mul_one _
    · rw [if_neg h, if_neg fun h' => h ⟨h'.1.1, h'.1.2, h'.2⟩, mul_zero]
  rw [VecGSanity.toLin_apply]
  exact (Finset.sum_congr rfl fun p _ => h p).trans (by simp)

theorem incl_proj_one (X : VecG k (1 : groupCohomology.mulCocycles₃ G kˣ)) (i j : X.ι) :
    VecGSanity.incl X i ≫ VecGSanity.proj X j =
      if h : i = j then eqToHom (by rw [h]) else 0 := by
  by_cases h : i = j
  · subst h
    rw [dif_pos rfl, VecGSanity.incl_proj]
    rfl
  · rw [dif_neg h, VecGSanity.incl_proj_of_ne X h]

theorem existsUnique_iso_single_of_simple_one {K : Type u} [Field K]
    (X : VecG K (1 : groupCohomology.mulCocycles₃ G Kˣ)) [Simple X] :
    ∃! g : G, Nonempty (X ≅ single K 1 g) := by
  obtain ⟨i, hi⟩ := VecG.exists_iso_single_of_simple X
  refine ⟨X.deg i, ⟨(asIso (VecG.incl X i)).symm⟩, fun g ⟨e⟩ => ?_⟩
  exact (VecGSanity.single_iso_iff K 1 g (X.deg i)).1 ⟨e.symm ≪≫ (asIso (VecG.incl X i)).symm⟩

/-- The action of a function `f` on `G` on the coordinate space of an object: the basis
vector `i` is multiplied by the value of `f` at the degree of `i`. -/
def funActOne (X : VecG k (1 : groupCohomology.mulCocycles₃ G kˣ)) (f : G → k) :
    (X.ι → k) →ₗ[k] (X.ι → k) where
  toFun v i := f (X.deg i) * v i
  map_add' _ _ := funext fun _ => mul_add _ _ _
  map_smul' _ _ := funext fun _ => mul_left_comm _ _ _

theorem funActOne_apply (X : VecG k (1 : groupCohomology.mulCocycles₃ G kˣ)) (f : G → k)
    (v : X.ι → k) (i : X.ι) : funActOne X f v i = f (X.deg i) * v i := rfl

theorem mem_component_iff_funActOne (X : VecG k (1 : groupCohomology.mulCocycles₃ G kˣ))
    (g : G) (v : X.ι → k) :
    v ∈ VecGSanity.component X g ↔ ∀ f : G → k, funActOne X f v = f g • v := by
  classical
  constructor
  · intro hv f
    funext i
    rw [funActOne_apply, Pi.smul_apply, smul_eq_mul]
    by_cases hi : X.deg i = g
    · rw [hi]
    · rw [hv i hi, mul_zero, mul_zero]
  · intro h i hi
    have h1 := congrFun (h (Pi.single g 1)) i
    rw [funActOne_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same, one_mul,
      Pi.single_eq_of_ne hi, zero_mul] at h1
    exact h1.symm

theorem toLin_funActOne {X Y : VecG k (1 : groupCohomology.mulCocycles₃ G kˣ)} (φ : X ⟶ Y)
    (f : G → k) (v : X.ι → k) :
    VecGSanity.toLin φ (funActOne X f v) = funActOne Y f (VecGSanity.toLin φ v) := by
  funext j
  rw [funActOne_apply, VecGSanity.toLin_apply, VecGSanity.toLin_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [funActOne_apply]
  by_cases hij : X.deg i = Y.deg j
  · rw [hij, mul_assoc]
  · rw [mat_eq_zero φ hij, mul_zero, mul_zero, mul_zero]

theorem existsUnique_toLin_eq_of_funActOne
    {X Y : VecG k (1 : groupCohomology.mulCocycles₃ G kˣ)} (φ : (X.ι → k) →ₗ[k] (Y.ι → k))
    (hφ : ∀ (f : G → k) v, φ (funActOne X f v) = funActOne Y f (φ v)) :
    ∃! m : X ⟶ Y, VecGSanity.toLin m = φ := by
  refine VecGSanity.existsUnique_toLin_eq φ fun g v hv => ?_
  rw [mem_component_iff_funActOne]
  intro f
  rw [← hφ, (mem_component_iff_funActOne X g v).1 hv f, map_smul]

end One

/-! ### The link with `VecG k 1` -/

section Link

variable (k : Type u) [CommRing k] (G : Type v) [Group G]

/-- `UntwistedVecG k G` is the category `Vec_G^ω` of `TensorCat.VecG` for the trivial
cocycle: the same type, with the same category, additive, linear and monoidal structures. -/
theorem untwistedVecG_eq_vecG_one :
    UntwistedVecG k G = VecG k (1 : groupCohomology.mulCocycles₃ G kˣ) ∧
      (UntwistedVecG.instCategory k G :
        Category (VecG k (1 : groupCohomology.mulCocycles₃ G kˣ))) = VecG.instCategory k 1 ∧
      (UntwistedVecG.instPreadditive k G :
        Preadditive (VecG k (1 : groupCohomology.mulCocycles₃ G kˣ))) =
          VecG.instPreadditive k 1 ∧
      (UntwistedVecG.instLinear k G :
        Linear k (VecG k (1 : groupCohomology.mulCocycles₃ G kˣ))) = VecG.instLinear k 1 ∧
      (UntwistedVecG.instMonoidalCategory k G :
        MonoidalCategory (VecG k (1 : groupCohomology.mulCocycles₃ G kˣ))) =
          VecG.instMonoidalCategory k 1 :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

end Link

/-! ### The associativity isomorphisms are identity maps -/

section Structure

variable (k : Type u) [CommRing k] (G : Type v) [Group G]

/-- The associator of `Vec_G` is the reassociation of triples of basis vectors, with no
scalar. -/
theorem associator_hom (X Y Z : UntwistedVecG k G) :
    (α_ X Y Z).hom =
      mono (Equiv.prodAssoc X.ι Y.ι Z.ι) (degPreserving_prodAssoc X Y Z) fun _ => 1 :=
  associator_hom_one X Y Z

/-- The unitors of `Vec_G` forget the basis vector of the unit object, with no scalar. -/
theorem unitors_hom (X : UntwistedVecG k G) :
    (λ_ X).hom = mono (Equiv.punitProd X.ι) (degPreserving_punitProd X) (fun _ => 1) ∧
      (ρ_ X).hom = mono (Equiv.prodPUnit X.ι) (degPreserving_prodPUnit X) (fun _ => 1) :=
  (VecGSanity.unitors_eq_mono_one_iff k (1 : groupCohomology.mulCocycles₃ G kˣ)).2
    ⟨(1 : groupCohomology.mulCocycles₃ G kˣ).2, fun _ _ => rfl⟩ X

/-- On coordinate vectors the associator is the identity map under the identification of
`(U ⊗ V) ⊗ W` with `U ⊗ (V ⊗ W)`: it only reassociates the coordinates. -/
theorem toLin_associator_hom (X Y Z : UntwistedVecG k G) (v : (X.ι × Y.ι) × Z.ι → k)
    (i : X.ι) (j : Y.ι) (l : Z.ι) :
    VecGSanity.toLin (α_ X Y Z).hom v (i, j, l) = v ((i, j), l) :=
  toLin_associator_hom_one X Y Z v i j l

/-- Among the categories `Vec_G^ω`, the one with the trivial cocycle is the only one whose
associativity isomorphisms are identity maps: all associators of `VecG k ω` are the
reassociations of triples of basis vectors, with no scalar, exactly when `ω = 1`, that is,
when `VecG k ω` is `UntwistedVecG k G`. -/
theorem associator_eq_mono_one_iff (ω : groupCohomology.mulCocycles₃ G kˣ) :
    (∀ X Y Z : VecG k ω, (α_ X Y Z).hom =
        mono (Equiv.prodAssoc X.ι Y.ι Z.ι) (degPreserving_prodAssoc X Y Z) fun _ => 1) ↔
      VecG k ω = UntwistedVecG k G ∧ ω = 1 := by
  constructor
  · intro H
    have hω : ω = 1 := by
      refine Subtype.ext (funext fun g => funext fun h => funext fun m => Units.ext ?_)
      have h1 := congrArg
        (fun f => mat f ((PUnit.unit, PUnit.unit), PUnit.unit)
          (PUnit.unit, PUnit.unit, PUnit.unit))
        (H (single k ω g) (single k ω h) (single k ω m))
      simp only [mat_mono_apply] at h1
      rw [VecGSanity.associator_single] at h1
      exact h1.trans (if_pos rfl)
    exact ⟨by rw [hω]; rfl, hω⟩
  · rintro ⟨-, rfl⟩
    exact associator_hom_one

/-- A category `Vec_G^ω` that is not `Vec_G`: for the cocycle `signed` on the group with two
elements, with value `-1` at the generator `a`, the associator of `(δ_a ⊗ δ_a) ⊗ δ_a` is not
the reassociation of basis vectors, and the cocycle is not the trivial one. -/
theorem associator_signed_ne :
    (α_ (single (ZMod 5) VecGSanity.signed VecGSanity.gen)
        (single (ZMod 5) VecGSanity.signed VecGSanity.gen)
        (single (ZMod 5) VecGSanity.signed VecGSanity.gen)).hom ≠
      mono (Equiv.prodAssoc PUnit PUnit PUnit) (degPreserving_prodAssoc _ _ _) (fun _ => 1) ∧
      VecGSanity.signed ≠ 1 := by
  have key : (α_ (single (ZMod 5) VecGSanity.signed VecGSanity.gen)
        (single (ZMod 5) VecGSanity.signed VecGSanity.gen)
        (single (ZMod 5) VecGSanity.signed VecGSanity.gen)).hom ≠
      mono (Equiv.prodAssoc PUnit PUnit PUnit) (degPreserving_prodAssoc _ _ _) (fun _ => 1) := by
    intro h
    have h1 := congrArg
      (fun f => mat f ((PUnit.unit, PUnit.unit), PUnit.unit) (PUnit.unit, PUnit.unit, PUnit.unit))
      h
    simp only [mat_mono_apply] at h1
    rw [VecGSanity.associator_signed.1] at h1
    revert h1
    decide
  refine ⟨key, fun h => key ?_⟩
  exact (associator_eq_mono_one_iff (ZMod 5) (Multiplicative (ZMod 2)) VecGSanity.signed).2
    ⟨by rw [h]; rfl, h⟩ _ _ _

end Structure

/-! ### The objects `δ_g` -/

section Singles

variable (k : Type u) [CommRing k] (G : Type v) [Group G]

/-- The object `δ_g` of `Vec_G`: the one-dimensional space placed in degree `g`. -/
abbrev delta (g : G) : UntwistedVecG k G := single k 1 g

/-- The tensor product is determined by `δ_g ⊗ δ_h ≅ δ_{gh}`, and the unit object is
`δ_1`. -/
theorem delta_tensor_delta :
    (∀ g h : G, Nonempty (delta k G g ⊗ delta k G h ≅ delta k G (g * h))) ∧
      𝟙_ (UntwistedVecG k G) = delta k G 1 :=
  ⟨fun g h => VecGSanity.single_tensor_single k 1 g h, rfl⟩

/-- There is no nonzero morphism `δ_g ⟶ δ_h` for `g ≠ h`, and the scalar multiples of the
identity of `δ_g` are all its endomorphisms and are in bijection with `k`: the object `δ_g`
is a free module of rank one placed in degree `g`. -/
theorem hom_delta :
    (∀ g h : G, g ≠ h → ∀ f : delta k G g ⟶ delta k G h, f = 0) ∧
      ∀ g : G, Function.Bijective fun c : k => c • 𝟙 (delta k G g) :=
  ⟨fun _ _ hgh f => VecGSanity.hom_single_eq_zero k 1 hgh f,
    fun g => VecGSanity.smul_id_single_bijective k 1 g⟩

/-- Over a nonzero ring the objects `δ_g` are pairwise non-isomorphic, one for each element
of the group. -/
theorem delta_iso_iff [Nontrivial k] (g h : G) :
    Nonempty (delta k G g ≅ delta k G h) ↔ g = h :=
  VecGSanity.single_iso_iff k 1 g h

/-- Every object is the direct sum of the objects `δ_g` spanned by its basis vectors: the
inclusions and projections of the basis vectors are orthogonal and add up to the identity. -/
theorem sum_proj_incl (X : UntwistedVecG k G) :
    ∃ (ι : ∀ i : X.ι, delta k G (X.deg i) ⟶ X) (π : ∀ i : X.ι, X ⟶ delta k G (X.deg i)),
      ∑ i, π i ≫ ι i = 𝟙 X ∧
        ∀ i j, ι i ≫ π j = if h : i = j then eqToHom (by rw [h]) else 0 :=
  ⟨VecGSanity.incl (ω := 1) X, VecGSanity.proj (ω := 1) X, VecGSanity.sum_proj_incl (ω := 1) X,
    incl_proj_one X⟩

/-- Over a field, up to isomorphism the simple objects of `Vec_G` are the objects `δ_g`, one
for each `g`: every `δ_g` is simple and every simple object is isomorphic to `δ_g` for
exactly one `g`. -/
theorem existsUnique_iso_delta_of_simple (K : Type u) [Field K] :
    (∀ g : G, Simple (delta K G g)) ∧
      ∀ X : UntwistedVecG K G, Simple X → ∃! g : G, Nonempty (X ≅ delta K G g) :=
  ⟨fun g => VecG.single_simple (ω := 1) g,
    fun X hX => @existsUnique_iso_single_of_simple_one G _ K _ X hX⟩

/-- Over a field, the number of classes of simple objects of `Vec_G` is the order of the
group. -/
theorem rank_eq (K : Type u) [Field K] : rank (UntwistedVecG K G) = Nat.card G :=
  VecG.rank_eq K 1

end Singles

/-! ### Graded vector spaces and linear maps that preserve the grading -/

section Graded

variable {k : Type u} [CommRing k] {G : Type v} [Group G]

/-- The coordinate space of an object is graded: it is spanned by its homogeneous
components, and a morphism acts on it by a linear map that preserves the grading,
compatibly with identities and composition. -/
theorem toLin_mem_component (X Y : UntwistedVecG k G) :
    ⨆ g, VecGSanity.component X g = ⊤ ∧
      (∀ (f : X ⟶ Y) (g : G), ∀ v ∈ VecGSanity.component X g,
        VecGSanity.toLin f v ∈ VecGSanity.component Y g) ∧
      VecGSanity.toLin (𝟙 X) = LinearMap.id ∧
      ∀ (Z : UntwistedVecG k G) (f : X ⟶ Y) (g : Y ⟶ Z),
        VecGSanity.toLin (f ≫ g) = (VecGSanity.toLin g).comp (VecGSanity.toLin f) :=
  ⟨VecGSanity.iSup_component (ω := 1) X,
    fun f g _ hv => VecGSanity.toLin_mem_component (ω := 1) f g hv,
    VecGSanity.toLin_id (ω := 1) X, fun _ f g => VecGSanity.toLin_comp (ω := 1) f g⟩

/-- The morphisms of `Vec_G` are exactly the linear maps that preserve the grading. -/
theorem existsUnique_toLin_eq {X Y : UntwistedVecG k G} (φ : (X.ι → k) →ₗ[k] (Y.ι → k))
    (hφ : ∀ g, ∀ v ∈ VecGSanity.component X g, φ v ∈ VecGSanity.component Y g) :
    ∃! f : X ⟶ Y, VecGSanity.toLin f = φ :=
  VecGSanity.existsUnique_toLin_eq (ω := 1) φ hφ

/-- The source's objects: over a field, every finite-dimensional vector space with a grading
by `G`, a decomposition into subspaces indexed by `G`, is the graded space of an object of
`Vec_G`. -/
theorem exists_linearEquiv_map_component {K : Type u} [Field K] {V : Type*} [AddCommGroup V]
    [Module K V] [FiniteDimensional K V] [DecidableEq G] (𝒱 : G → Submodule K V)
    (h : DirectSum.IsInternal 𝒱) :
    ∃ (X : UntwistedVecG K G) (e : (X.ι → K) ≃ₗ[K] V),
      ∀ g, (VecGSanity.component X g).map e.toLinearMap = 𝒱 g :=
  VecGSanity.exists_linearEquiv_map_component 1 𝒱 h

end Graded

/-! ### Modules over the algebra of functions on the group -/

section Functions

variable {k : Type u} [CommRing k] {G : Type v} [Group G]

/-- The action of a function `f` on `G` on the coordinate space of an object of `Vec_G`: the
basis vector `i` is multiplied by the value of `f` at the degree of `i`. -/
def funAct (X : UntwistedVecG k G) (f : G → k) : (X.ι → k) →ₗ[k] (X.ι → k) :=
  funActOne X f

/-- The coordinate space of an object is a module over the algebra of functions on `G`: the
action is multiplicative, unital and linear in the function. -/
theorem funAct_algebra (X : UntwistedVecG k G) :
    funAct X 1 = LinearMap.id ∧
      (∀ f f' : G → k, funAct X (f * f') = (funAct X f).comp (funAct X f')) ∧
      (∀ f f' : G → k, funAct X (f + f') = funAct X f + funAct X f') ∧
      ∀ (c : k) (f : G → k), funAct X (c • f) = c • funAct X f :=
  ⟨LinearMap.ext fun _ => funext fun _ => one_mul _,
    fun _ _ => LinearMap.ext fun _ => funext fun _ => mul_assoc _ _ _,
    fun _ _ => LinearMap.ext fun _ => funext fun _ => add_mul _ _ _,
    fun _ _ => LinearMap.ext fun _ => funext fun _ => mul_assoc _ _ _⟩

/-- The evaluation module: on `δ_g` a function `f` acts as multiplication by `f g`. -/
theorem funAct_delta (g : G) (f : G → k) (v : PUnit → k) :
    funAct (delta k G g) f v = f g • v := rfl

/-- The grading is given by the action of the functions: the homogeneous component of degree
`g` is the space of vectors on which every function `f` acts as multiplication by `f g`. -/
theorem mem_component_iff_funAct (X : UntwistedVecG k G) (g : G) (v : X.ι → k) :
    v ∈ VecGSanity.component X g ↔ ∀ f : G → k, funAct X f v = f g • v :=
  mem_component_iff_funActOne X g v

/-- A morphism acts by a linear map that commutes with the action of every function. -/
theorem toLin_funAct {X Y : UntwistedVecG k G} (φ : X ⟶ Y) (f : G → k) (v : X.ι → k) :
    VecGSanity.toLin φ (funAct X f v) = funAct Y f (VecGSanity.toLin φ v) :=
  toLin_funActOne φ f v

/-- The morphisms of `Vec_G` are exactly the maps of modules over the algebra of functions
on `G`: every linear map between the coordinate spaces that commutes with the action of all
functions is the linear map of a unique morphism. -/
theorem existsUnique_toLin_eq_of_funAct {X Y : UntwistedVecG k G}
    (φ : (X.ι → k) →ₗ[k] (Y.ι → k)) (hφ : ∀ (f : G → k) v, φ (funAct X f v) = funAct Y f (φ v)) :
    ∃! m : X ⟶ Y, VecGSanity.toLin m = φ :=
  existsUnique_toLin_eq_of_funActOne φ hφ

end Functions

/-! ### Graded dimensions -/

section Dimensions

variable {k : Type u} [CommRing k] {G : Type v} [Group G]

/-- Over a nonzero ring, two objects of `Vec_G` are isomorphic exactly when they have the
same graded dimensions. -/
theorem nonempty_iso_iff_card_fibre_eq [Nontrivial k] (X Y : UntwistedVecG k G) :
    Nonempty (X ≅ Y) ↔
      ∀ g, Nat.card {i : X.ι // X.deg i = g} = Nat.card {j : Y.ι // Y.deg j = g} :=
  VecGSanity.nonempty_iso_iff_card_fibre_eq (ω := 1) X Y

/-- The graded dimensions of a tensor product, for a finite group, are given by
convolution. -/
theorem card_fibre_tensor [Fintype G] (X Y : UntwistedVecG k G) (g : G) :
    Nat.card {p : (X ⊗ Y).ι // (X ⊗ Y).deg p = g} =
      ∑ x : G, Nat.card {i : X.ι // X.deg i = x} * Nat.card {j : Y.ι // Y.deg j = x⁻¹ * g} :=
  VecGSanity.card_fibre_tensor (ω := 1) X Y g

end Dimensions

/-! ### Trivial, nontrivial and non-commutative groups -/

section Groups

variable (k : Type u) [CommRing k] (G : Type v) [Group G]

/-- For the trivial group, `Vec_G` is the category of matrices: every matrix is a
morphism. -/
theorem mat_surjective_of_subsingleton [Subsingleton G] (X Y : UntwistedVecG k G) :
    Function.Surjective (mat : (X ⟶ Y) → Matrix X.ι Y.ι k) :=
  VecGSanity.mat_surjective_of_subsingleton (ω := 1) X Y

/-- For a nontrivial group and a nonzero ring, `Vec_G` has two nonzero objects with no
nonzero morphism from the first to the second: the grading is not forgotten. -/
theorem exists_hom_eq_zero [Nontrivial k] [Nontrivial G] :
    ∃ X Y : UntwistedVecG k G, 𝟙 X ≠ 0 ∧ 𝟙 Y ≠ 0 ∧ ∀ f : X ⟶ Y, f = 0 := by
  obtain ⟨g, hg⟩ := exists_ne (1 : G)
  exact ⟨delta k G g, delta k G 1, VecGSanity.id_single_ne_zero k 1 g,
    VecGSanity.id_single_ne_zero k 1 1, fun f => VecGSanity.hom_single_eq_zero k 1 hg f⟩

/-- For a group that is not commutative and a nonzero ring, the tensor product of `Vec_G` is
not commutative: there are objects `X` and `Y` with `X ⊗ Y` not isomorphic to `Y ⊗ X`. -/
theorem exists_not_iso_tensor_swap [Nontrivial k] (h : ∃ g h : G, g * h ≠ h * g) :
    ∃ X Y : UntwistedVecG k G, IsEmpty (X ⊗ Y ≅ Y ⊗ X) := by
  obtain ⟨g, h, hgh⟩ := h
  exact ⟨delta k G g, delta k G h, VecGSanity.not_iso_tensor_swap k 1 hgh⟩

end Groups

end TensorCat.UntwistedVecGSanity
