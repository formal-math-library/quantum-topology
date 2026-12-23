import Canon.RepresentationTheory.Semisimplification.JordanHolder
import Canon.Topology.Algebra.Module.LinearlyCompact
import Mathlib.Algebra.Lie.Basic
import Mathlib.CategoryTheory.Linear.Basic
import Mathlib.LinearAlgebra.TensorProduct.Associator
import Mathlib.Topology.Algebra.UniformRing

open TensorProduct Topology

universe u v w w₁ w₂

variable (k : Type u) [Field k]

/-- A *commutative topological associative algebra*: a topological associative algebra whose
product is commutative. The source asks that `A ⊗→ A → A` factor through `A ⊗! A` and be
commutative there. For a topological associative algebra (open left ideals a basis at `0`) with
commutative product, the open ideals are two-sided. So the factorisation through `⊗!` holds
automatically and `A = lim A/I` over discrete commutative quotients.
See more: Frenkel–Gaitsgory, Local geometric Langlands correspondence and affine Kac–Moody
algebras, §19.1, prose (p. 112).
Catalogue: rt-def-commutative-topological-associative-algebra. -/
class IsCommTopologicalAssocAlgebra (A : Type v) [Ring A] [Algebra k A] [UniformSpace A]
    [IsUniformAddGroup A] : Prop extends IsTopologicalAssocAlgebra k A where
  /-- The product is commutative. -/
  mul_comm (a b : A) : a * b = b * a

/-- A *topological Lie algebra*: `g ∈ Top` with a Lie bracket `g ⊗* g → g`, i.e. a Lie algebra
whose bracket `g ⊗ g → g` is continuous for the `⊗*` topology (the bracket is jointly
continuous at `0` and separately continuous). Antisymmetry and Jacobi are Mathlib's `LieRing`.
See more: Frenkel–Gaitsgory, Local geometric Langlands correspondence and affine Kac–Moody
algebras, §19.1, prose (p. 112).
Catalogue: rt-def-topological-lie-algebra-discrete-modules. -/
class IsTopologicalLieAlgebra (g : Type v) [LieRing g] [LieAlgebra k g] [UniformSpace g]
    [IsUniformAddGroup g] : Prop extends IsCompleteLinearTopology k g where
  /-- The bracket `g ⊗* g → g` is continuous. -/
  continuous_lie : Continuous[TensorProduct.starTopology g g, _]
    (TensorProduct.lift (LinearMap.mk₂ k (fun x y : g => ⁅x, y⁆) add_lie smul_lie lie_add lie_smul))

/-- A *discrete module* over a topological Lie algebra `g`: a Lie module `M` (a vector space
with a bracket-compatible action) whose action `g ⊗* M → M` is continuous for `M` discrete, i.e.
the stabiliser of every vector is open in `g`.
See more: Frenkel–Gaitsgory, Local geometric Langlands correspondence and affine Kac–Moody
algebras, §19.1, prose (p. 112).
Catalogue: rt-def-topological-lie-algebra-discrete-modules. -/
class LieModule.IsDiscrete (g : Type v) [LieRing g] [LieAlgebra k g] [TopologicalSpace g]
    (M : Type w) [AddCommGroup M] [Module k M] [LieRingModule g M] [LieModule k g M] : Prop where
  /-- The stabiliser `{x | ⁅x, m⁆ = 0}` of each vector is open. -/
  isOpen_setOf_lie_eq_zero (m : M) : IsOpen {x : g | ⁅x, m⁆ = 0}

open CategoryTheory in
/-- An *action `V × X → Y`* of a topological `k`-vector space `V` on objects `X`, `Y` of a
`k`-linear abelian category `C` satisfying (*) (`hC`, every object is the inductive limit of its
compact subobjects): a map `V ⊗ X → Y` in `C`, i.e. a `k`-linear map `V → Hom(X, Y)`, such that
for every compact subobject `X' ⊆ X` (`Hom(X', -)` commutes with direct sums,
`CategoryTheory.IsDirectSumCompact`) the map `V ⊗ X' → Y` factors through a discrete quotient
`V/U` (`U` open).
See more: Frenkel–Gaitsgory, Local geometric Langlands correspondence and affine Kac–Moody
algebras, §19.6, prose (p. 116).
Catalogue: rt-def-action-v-x-y-topological-vector-space-objects-c-continuity. -/
structure TopologicalAction (C : Type w₁) [Category.{w₂} C] [Abelian C] [Linear k C]
    (_hC : IsGeneratedByCompactSubobjects C) (V : Type v) [AddCommGroup V] [Module k V]
    [TopologicalSpace V] [IsTopologicalAddGroup V] (X Y : C) where
  /-- The action `V ⊗ X → Y` as a `k`-linear map `V → Hom(X, Y)`. -/
  act : V →ₗ[k] (X ⟶ Y)
  /-- Continuity: on a compact subobject `X'`, the action factors through `V/U`, `U` open. -/
  exists_isOpen (X' : Subobject X) (hX' : IsDirectSumCompact (X' : C)) :
    ∃ U : Submodule k V, IsOpen (U : Set V) ∧ ∀ v ∈ U, X'.arrow ≫ act v = 0

open CategoryTheory in
/-- An *action of a topological Lie algebra `g` on `X ∈ C`* (`C` a `k`-linear abelian category
satisfying (*)): an action `g × X → X` such that the commutator of the two iterated actions
`(g ⊗* g) × X → X` equals the action through the bracket, as morphisms of `C`:
`a⁅x, y⁆ = a x ∘ a y - a y ∘ a x`, i.e. `a⁅x, y⁆ = a y ≫ a x - a x ≫ a y`.
See more: Frenkel–Gaitsgory, Local geometric Langlands correspondence and affine Kac–Moody
algebras, §19.8, prose (p. 118).
Catalogue: rt-def-action-topological-lie-algebra-object-c. -/
structure TopologicalLieAction (C : Type w₁) [Category.{w₂} C] [Abelian C] [Linear k C]
    (hC : IsGeneratedByCompactSubobjects C) (g : Type v) [LieRing g] [LieAlgebra k g]
    [TopologicalSpace g] [IsTopologicalAddGroup g] (X : C)
    extends TopologicalAction k C hC g X X where
  /-- The action intertwines the bracket with the commutator of the iterated actions. -/
  map_lie (x y : g) : act ⁅x, y⁆ = act y ≫ act x - act x ≫ act y

/-- An *action `V × X → Y`* for `C = R`-mod, the specialisation of `TopologicalAction` to
`C = ModuleCat R` stated on the modules themselves: a map `V ⊗ X → Y` in `C` (`k`-bilinear,
`R`-linear in `X`) such that for every compact subobject `X' ⊆ X` (`Hom(X', -)` commutes with
direct sums in `R`-mod, `CategoryTheory.IsDirectSumCompact`) the map `V ⊗ X' → Y` factors through
a discrete quotient `V/U` (`U` open).
See more: Frenkel–Gaitsgory, Local geometric Langlands correspondence and affine Kac–Moody
algebras, §19.6, prose (p. 116).
Catalogue: rt-def-action-v-x-y-topological-vector-space-objects-c-continuity. -/
structure ModuleTopologicalAction (R : Type w) [Ring R] [Algebra k R] (V : Type v)
    [AddCommGroup V] [Module k V] [TopologicalSpace V] [IsTopologicalAddGroup V] (X : Type w₁)
    (Y : Type w₂) [AddCommGroup X] [Module k X] [Module R X] [IsScalarTower k R X]
    [AddCommGroup Y] [Module k Y] [Module R Y] [IsScalarTower k R Y] where
  /-- The action `V ⊗ X → Y` as a bilinear map. -/
  toLinearMap : V →ₗ[k] X →ₗ[k] Y
  /-- The map is a morphism of `C`: `R`-linear in `X`. -/
  map_smul (v : V) (r : R) (x : X) : toLinearMap v (r • x) = r • toLinearMap v x
  /-- Continuity: on a compact subobject `X'`, the action factors through `V/U`, `U` open. -/
  exists_isOpen (X' : Submodule R X)
      (hX' : CategoryTheory.IsDirectSumCompact (ModuleCat.of R X')) :
    ∃ U : Submodule k V, IsOpen (U : Set V) ∧ ∀ v ∈ U, ∀ x ∈ X', toLinearMap v x = 0

/-- An *action of a topological Lie algebra `g` on `X ∈ C`* for `C = R`-mod, the specialisation of
`TopologicalLieAction` to `C = ModuleCat R` stated on the module itself: an action `g × X → X`
such that `a⁅x, y⁆ = a x ∘ a y - a y ∘ a x`.
See more: Frenkel–Gaitsgory, Local geometric Langlands correspondence and affine Kac–Moody
algebras, §19.8, prose (p. 118).
Catalogue: rt-def-action-topological-lie-algebra-object-c. -/
structure ModuleTopologicalLieAction (R : Type w) [Ring R] [Algebra k R] (g : Type v) [LieRing g]
    [LieAlgebra k g] [TopologicalSpace g] [IsTopologicalAddGroup g] (X : Type w₁) [AddCommGroup X]
    [Module k X] [Module R X] [IsScalarTower k R X] extends ModuleTopologicalAction k R g X X where
  /-- The action intertwines the bracket with the commutator of the iterated actions. -/
  map_lie (x y : g) (m : X) :
    toLinearMap ⁅x, y⁆ m = toLinearMap x (toLinearMap y m) - toLinearMap y (toLinearMap x m)

section Coaction

variable {k} (V₁ : Type v) (V₂ : Type w) [AddCommGroup V₁] [Module k V₁] [UniformSpace V₁]
  [IsUniformAddGroup V₁] [IsCompleteLinearTopology k V₁] [AddCommGroup V₂] [Module k V₂]
  [UniformSpace V₂] [IsUniformAddGroup V₂] [IsCompleteLinearTopology k V₂]

/-- The slant map `id ⊗ ψ : V₁ ⊗! V₂ → V₁` for a continuous functional `ψ` on `V₂`: the
extension to the completion of `x ⊗ y ↦ ψ(y) x`.
See more: Frenkel–Gaitsgory, Local geometric Langlands correspondence and affine Kac–Moody
algebras, §19.2, prose (pp. 112–113).
Catalogue: rt-def-action-group-ind-scheme-topological-vector-space. -/
noncomputable def TensorProduct.completedShriek.rslant (ψ : Module.topDual k V₂) :
    (TensorProduct.completedShriek k V₁ V₂).carrier → V₁ :=
  letI := TensorProduct.shriekTopology (k := k) V₁ V₂
  haveI : IsTopologicalAddGroup (V₁ ⊗[k] V₂) := Submodule.isTopologicalAddGroup_linearTopologyOf k _
  letI := IsTopologicalAddGroup.rightUniformSpace (V₁ ⊗[k] V₂)
  UniformSpace.Completion.extension (TensorProduct.rid k V₁ ∘ₗ TensorProduct.map LinearMap.id ψ.1)

/-- The slant map `φ ⊗ id : V₁ ⊗! V₂ → V₂` for a continuous functional `φ` on `V₁`: the
extension to the completion of `x ⊗ y ↦ φ(x) y`.
See more: Frenkel–Gaitsgory, Local geometric Langlands correspondence and affine Kac–Moody
algebras, §19.2, prose (pp. 112–113).
Catalogue: rt-def-action-group-ind-scheme-topological-vector-space. -/
noncomputable def TensorProduct.completedShriek.lslant (φ : Module.topDual k V₁) :
    (TensorProduct.completedShriek k V₁ V₂).carrier → V₂ :=
  letI := TensorProduct.shriekTopology (k := k) V₁ V₂
  haveI : IsTopologicalAddGroup (V₁ ⊗[k] V₂) := Submodule.isTopologicalAddGroup_linearTopologyOf k _
  letI := IsTopologicalAddGroup.rightUniformSpace (V₁ ⊗[k] V₂)
  UniformSpace.Completion.extension (TensorProduct.lid k V₂ ∘ₗ TensorProduct.map φ.1 LinearMap.id)

omit [IsUniformAddGroup V₁] [IsCompleteLinearTopology k V₁] [IsUniformAddGroup V₂]
  [IsCompleteLinearTopology k V₂] in
/-- Obligation of `TensorProduct.completedShriek.shriekCoe`: the `⊗!` topology on `V₁ ⊗ V₂` is
`k`-linear, the open subspaces form a basis at `0`.
See more: Frenkel–Gaitsgory, Local geometric Langlands correspondence and affine Kac–Moody
algebras, §19.1, prose, following [CHA1] (p. 111).
Catalogue: rt-def-action-group-ind-scheme-topological-vector-space. -/
private theorem TensorProduct.isLinearTopology_shriekTopology :
    letI := TensorProduct.shriekTopology (k := k) V₁ V₂
    IsLinearTopology k (V₁ ⊗[k] V₂) := by
  let _ := TensorProduct.shriekTopology (k := k) V₁ V₂
  have key : ∀ u : Set (V₁ ⊗[k] V₂), IsOpen u → ∀ a ∈ u,
      ∃ N : Submodule k (V₁ ⊗[k] V₂), IsOpen (N : Set (V₁ ⊗[k] V₂)) ∧ ∀ x, x - a ∈ N → x ∈ u := by
    intro u hu
    induction hu with
    | basic s hs =>
      obtain ⟨L, hL, m, rfl⟩ := hs
      intro a ha
      refine ⟨L, TopologicalSpace.isOpen_generateFrom_of_mem ⟨L, hL, 0, by
        simp only [sub_zero]; rfl⟩, fun x hx => ?_⟩
      have := L.add_mem hx ha
      rwa [sub_add_sub_cancel] at this
    | univ =>
      exact fun a _ => ⟨⊤, by simp only [Submodule.top_coe, isOpen_univ], fun _ _ => trivial⟩
    | inter s t _ _ ihs iht =>
      rintro a ⟨has, hat⟩
      obtain ⟨N₁, h₁, hs₁⟩ := ihs a has
      obtain ⟨N₂, h₂, hs₂⟩ := iht a hat
      exact ⟨N₁ ⊓ N₂, h₁.inter h₂, fun x hx => ⟨hs₁ x hx.1, hs₂ x hx.2⟩⟩
    | sUnion S _ ih =>
      rintro a ⟨s, hs, has⟩
      obtain ⟨N, hN, hsub⟩ := ih s hs a has
      exact ⟨N, hN, fun x hx => ⟨s, hs, hsub x hx⟩⟩
  refine ⟨Filter.HasBasis.mk fun t =>
    ⟨fun ht => ?_, fun ⟨N, hN, hsub⟩ => Filter.mem_of_superset hN hsub⟩⟩
  obtain ⟨u, hut, hu, h0⟩ := mem_nhds_iff.1 ht
  obtain ⟨N, hN, hsub⟩ := key u hu 0 h0
  exact ⟨N, hN.mem_nhds N.zero_mem, fun x hx => hut (hsub x (by rwa [sub_zero]))⟩

/-- The canonical map `V₁ ⊗ V₂ → V₁ ⊗! V₂` into the completion, `x ⊗ y ↦ x ⊗ y`. With it the
elements of `O_G ⊗! V` coming from the algebraic tensor product, such as the trivial coaction
`v ↦ 1 ⊗ v`, can be written.
See more: Frenkel–Gaitsgory, Local geometric Langlands correspondence and affine Kac–Moody
algebras, §19.2, prose (pp. 112–113).
Catalogue: rt-def-action-group-ind-scheme-topological-vector-space. -/
noncomputable def TensorProduct.completedShriek.shriekCoe :
    V₁ ⊗[k] V₂ →ₗ[k] (TensorProduct.completedShriek k V₁ V₂).carrier :=
  letI := TensorProduct.shriekTopology (k := k) V₁ V₂
  haveI : IsTopologicalAddGroup (V₁ ⊗[k] V₂) := Submodule.isTopologicalAddGroup_linearTopologyOf k _
  haveI : IsLinearTopology k (V₁ ⊗[k] V₂) := TensorProduct.isLinearTopology_shriekTopology V₁ V₂
  letI := IsTopologicalAddGroup.rightUniformSpace (V₁ ⊗[k] V₂)
  haveI := isUniformAddGroup_of_addCommGroup (G := V₁ ⊗[k] V₂)
  haveI := IsLinearTopology.continuousConstSMul_of_field k (M := V₁ ⊗[k] V₂)
  haveI : UniformContinuousConstSMul k (V₁ ⊗[k] V₂) := ⟨fun c =>
    uniformContinuous_addMonoidHom_of_continuous (f := DistribSMul.toAddMonoidHom _ c)
      (continuous_const_smul c)⟩
  { toFun := ((↑) : V₁ ⊗[k] V₂ → UniformSpace.Completion (V₁ ⊗[k] V₂))
    map_add' := UniformSpace.Completion.coe_add
    map_smul' := fun c x => UniformSpace.Completion.coe_smul c x }

end Coaction

open TensorProduct.completedShriek in
/-- The laws of the comultiplication `Δ : O_G → O_G ⊗! O_G` and counit `ε` of a group
ind-scheme `G = Spec O_G` (`O_G = A`): `Δ` is co-associative, `(Δ ⊗ id) ∘ Δ = (id ⊗ Δ) ∘ Δ`,
paired with `φ₁ ⊗ φ₂ ⊗ φ₃`, and co-unital, `(ε ⊗ id) ∘ Δ = id = (id ⊗ ε) ∘ Δ`. The algebra-map
laws of `Δ` and `ε` are the extension `IndAffineGroup.IsBialgebra`.
See more: Frenkel–Gaitsgory, Local geometric Langlands correspondence and affine Kac–Moody
algebras, §19.2, prose (p. 112).
Catalogue: rt-def-action-group-ind-scheme-topological-vector-space. -/
class IndAffineGroup.IsCoassocCounital (A : Type v) [CommRing A] [Algebra k A] [UniformSpace A]
    [IsUniformAddGroup A] [IsCommTopologicalAssocAlgebra k A]
    (comul : A →L[k] (TensorProduct.completedShriek k A A).carrier)
    (counit : Module.topDual k A) : Prop where
  /-- Co-associativity: `⟨φ₁ ⊗ φ₂ ⊗ φ₃, (id ⊗ Δ) Δ f⟩ = ⟨φ₁ ⊗ φ₂ ⊗ φ₃, (Δ ⊗ id) Δ f⟩`. -/
  coassoc (φ₁ φ₂ φ₃ : Module.topDual k A) (f : A) :
    φ₁.1 (rslant A A φ₂ (comul (rslant A A φ₃ (comul f)))) =
      φ₂.1 (rslant A A φ₃ (comul (lslant A A φ₁ (comul f))))
  /-- Left counit: `(ε ⊗ id) ∘ Δ = id`. -/
  lslant_counit_comul (f : A) : lslant A A counit (comul f) = f
  /-- Right counit: `(id ⊗ ε) ∘ Δ = id`. -/
  rslant_counit_comul (f : A) : rslant A A counit (comul f) = f

open TensorProduct.completedShriek in
/-- The laws of the comultiplication `Δ : O_G → O_G ⊗! O_G` and counit `ε` of a group
ind-scheme `G = Spec O_G` (`O_G = A`), with `Δ` and `ε` algebra maps: co-associativity and
co-unitality (`IndAffineGroup.IsCoassocCounital`), `Δ1 = 1 ⊗ 1`, `Δ(fg) = Δf Δg` in the completion
`A ⊗! A` of the ring `A ⊗ A` (its product extends that of `A ⊗ A`), `ε1 = 1`, `ε(fg) = ε(f)ε(g)`.
These are the laws of a monoid ind-scheme. The antipode is not imposed: the action of §19.2 is
defined through `Δ` and `ε` alone, and every group ind-scheme satisfies these laws.
See more: Frenkel–Gaitsgory, Local geometric Langlands correspondence and affine Kac–Moody
algebras, §19.2, prose (p. 112).
Catalogue: rt-def-action-group-ind-scheme-topological-vector-space. -/
class IndAffineGroup.IsBialgebra (A : Type v) [CommRing A] [Algebra k A] [UniformSpace A]
    [IsUniformAddGroup A] [IsCommTopologicalAssocAlgebra k A]
    (comul : A →L[k] (TensorProduct.completedShriek k A A).carrier)
    (counit : Module.topDual k A) : Prop
    extends IndAffineGroup.IsCoassocCounital k A comul counit where
  /-- `Δ1 = 1 ⊗ 1`. -/
  comul_one : comul 1 = shriekCoe A A (1 ⊗ₜ 1)
  /-- `Δ(fg) = Δf Δg`, the product of the completion of the ring `A ⊗ A`. -/
  comul_mul (f g : A) :
    letI := TensorProduct.shriekTopology (k := k) A A
    haveI : IsTopologicalAddGroup (A ⊗[k] A) :=
      Submodule.isTopologicalAddGroup_linearTopologyOf k _
    letI := IsTopologicalAddGroup.rightUniformSpace (A ⊗[k] A)
    let c : A → UniformSpace.Completion (A ⊗[k] A) := fun f => comul f
    c (f * g) = c f * c g
  /-- `ε1 = 1`. -/
  counit_one : counit.1 1 = 1
  /-- `ε(fg) = ε(f)ε(g)`. -/
  counit_mul (f g : A) : counit.1 (f * g) = counit.1 f * counit.1 g

open TensorProduct.completedShriek in
/-- An *action of a group ind-scheme `G = Spec O_G`* (`O_G = A`, a commutative topological
algebra, with co-associative, co-unital comultiplication `Δ : A → A ⊗! A` and counit `ε`, both
algebra maps, `IndAffineGroup.IsBialgebra`) on a topological vector space `V`: a continuous coaction
`a : V → A ⊗! V` whose two composites `V ⇒ A ⊗! A ⊗! V`, `(Δ ⊗ id) ∘ a` and `(id ⊗ a) ∘ a`,
coincide. Both sides are paired with `φ₁ ⊗ φ₂ ⊗ ψ`. The counit law `(ε ⊗ id) ∘ a = id` is left
implicit in the source. It is imposed here; without it the zero map would be an action.
See more: Frenkel–Gaitsgory, Local geometric Langlands correspondence and affine Kac–Moody
algebras, §19.2, prose (pp. 112–113).
Catalogue: rt-def-action-group-ind-scheme-topological-vector-space. -/
structure IndAffineGroup.Action (A : Type v) [CommRing A] [Algebra k A] [UniformSpace A]
    [IsUniformAddGroup A] [IsCommTopologicalAssocAlgebra k A]
    (comul : A →L[k] (TensorProduct.completedShriek k A A).carrier) (counit : Module.topDual k A)
    [IndAffineGroup.IsBialgebra k A comul counit] (V : Type w) [AddCommGroup V] [Module k V]
    [UniformSpace V] [IsUniformAddGroup V] [IsCompleteLinearTopology k V] where
  /-- The coaction `V → O_G ⊗! V`. -/
  coact : V →L[k] (TensorProduct.completedShriek k A V).carrier
  /-- Coassociativity: `⟨φ₁ ⊗ φ₂ ⊗ ψ, (Δ ⊗ id) a v⟩ = ⟨φ₁ ⊗ φ₂ ⊗ ψ, (id ⊗ a) a v⟩`. -/
  coassoc (φ₁ φ₂ : Module.topDual k A) (ψ : Module.topDual k V) (v : V) :
    φ₁.1 (rslant A A φ₂ (comul (rslant A V ψ (coact v)))) =
      φ₂.1 (rslant A V ψ (coact (lslant A V φ₁ (coact v))))
  /-- Counit: `(ε ⊗ id) ∘ a = id`. -/
  counit_coact (v : V) : lslant A V counit (coact v) = v
