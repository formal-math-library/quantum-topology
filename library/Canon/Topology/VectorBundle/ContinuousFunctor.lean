import Canon.Topology.VectorBundle.Trivialization
import Mathlib.Algebra.Category.FGModuleCat.Basic
import Mathlib.CategoryTheory.Core
import Mathlib.CategoryTheory.Pi.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Topology.Algebra.Module.ModuleTopology

universe u

open CategoryTheory Bundle Topology

namespace FGModuleCat

/-- The category `𝒱` of finite-dimensional real vector spaces and their isomorphisms: the core
(maximal subgroupoid) of `FGModuleCat ℝ`; a zero-dimensional space is an object.
Original citation: Milnor, Stasheff, Characteristic Classes, §3.
See more: Malkiewich, Spectra and stable homotopy theory, Example 3.1.24; Heunen–Vicary, Categorical
Quantum Mechanics, Proposition 0.37.
Catalogue: ht-def-the-category-cl-of-finite-dimensional-real-vector-spaces-and. -/
abbrev RealIsoCat : Type (u + 1) := Core (FGModuleCat.{u} ℝ)

namespace RealIsoCat

/-- A finite-dimensional real vector space as an object of `𝒱`.
Original citation: Milnor, Stasheff, Characteristic Classes, §3.
See more: Malkiewich, Spectra and stable homotopy theory, Example 3.1.24; Heunen–Vicary, Categorical
Quantum Mechanics, Proposition 0.37.
Catalogue: ht-def-the-category-cl-of-finite-dimensional-real-vector-spaces-and. -/
abbrev mk (V : Type u) [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V] : RealIsoCat.{u} :=
  ⟨FGModuleCat.of ℝ V⟩

/-- The linear map underlying a morphism of `𝒱`.
Original citation: Milnor, Stasheff, Characteristic Classes, §3.
See more: Malkiewich, Spectra and stable homotopy theory, Example 3.1.24; Heunen–Vicary, Categorical
Quantum Mechanics, Proposition 0.37.
Catalogue: ht-def-the-category-cl-of-finite-dimensional-real-vector-spaces-and. -/
def toLinearMap {X Y : RealIsoCat.{u}} (f : X ⟶ Y) : X.of →ₗ[ℝ] Y.of := f.iso.hom.hom.hom

/-- The linear isomorphism underlying a morphism of `𝒱`.
Original citation: Milnor, Stasheff, Characteristic Classes, §3.
See more: Malkiewich, Spectra and stable homotopy theory, Example 3.1.24; Heunen–Vicary, Categorical
Quantum Mechanics, Proposition 0.37.
Catalogue: ht-def-the-category-cl-of-finite-dimensional-real-vector-spaces-and. -/
def toLinearEquiv {X Y : RealIsoCat.{u}} (f : X ⟶ Y) : X.of ≃ₗ[ℝ] Y.of := isoToLinearEquiv f.iso

/-- A linear isomorphism `V ≃ W` as a morphism `V ⟶ W` of `𝒱`.
Original citation: Milnor, Stasheff, Characteristic Classes, §3.
See more: Malkiewich, Spectra and stable homotopy theory, Example 3.1.24; Heunen–Vicary, Categorical
Quantum Mechanics, Proposition 0.37.
Catalogue: ht-def-the-category-cl-of-finite-dimensional-real-vector-spaces-and. -/
def homMk {V W : Type u} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V] [AddCommGroup W]
    [Module ℝ W] [FiniteDimensional ℝ W] (e : V ≃ₗ[ℝ] W) : mk V ⟶ mk W :=
  ⟨e.toFGModuleCatIso⟩

/-- A functor `T : 𝒱 × ⋯ × 𝒱 → 𝒱` of `k` variables is *continuous* if for all objects
`X, Y` the map `(f_1, …, f_k) ↦ T(f_1, …, f_k)` from `∏ᵢ Iso(X_i, Y_i)` to `Hom(T X, T Y)` is
continuous, each `Iso(X_i, Y_i)` carrying the subspace topology of the finite-dimensional space
`Hom(X_i, Y_i)` with its natural (module) topology. For `k = 0` every functor is continuous.
Original citation: Milnor, Stasheff, Characteristic Classes, §3.
See more: Malkiewich, Spectra and stable homotopy theory, Example 3.1.24; Heunen–Vicary, Categorical
Quantum Mechanics, Proposition 0.37.
Catalogue: ht-def-continuous-functor-of-vector-spaces. -/
def IsContinuous {k : ℕ} (T : (Fin k → RealIsoCat.{u}) ⥤ RealIsoCat.{u}) : Prop :=
  ∀ X Y : Fin k → RealIsoCat.{u},
    Continuous[.induced (fun f : X ⟶ Y => fun i => toLinearMap (f i)) (moduleTopology ℝ _),
      moduleTopology ℝ ((T.obj X).of →ₗ[ℝ] (T.obj Y).of)] fun f => toLinearMap (T.map f)

/-- The duality functor `V ↦ Hom(V, ℝ)` on `𝒱`, made covariant on isomorphisms as in the
source: `f : V ≅ W` goes to `(f⁻¹)* : V* → W*`, `φ ↦ φ ∘ f⁻¹`.
Original citation: Milnor, Stasheff, Characteristic Classes, §3.
See more: Bauer, Characteristic classes in topology, geometry, and algebra; Cohen, Bundles, Homotopy,
and Manifolds; Cohen, Bundles, Manifolds, and Homotopy.
Catalogue: ht-def-dual-vector-bundle-2. -/
noncomputable def dualFunctor : RealIsoCat.{u} ⥤ RealIsoCat.{u} where
  obj X := mk (Module.Dual ℝ X.of)
  map f := homMk (toLinearEquiv f).symm.dualMap
  map_id _ := by ext; rfl
  map_comp _ _ := by ext; rfl

/-- The tensor-product functor `(V, W) ↦ V ⊗ W` of two variables, `(f, g) ↦ f ⊗ g`.
Original citation: Milnor, Stasheff, Characteristic Classes, §3.
See more: Bauer, Characteristic classes in topology, geometry, and algebra; Cohen, Bundles, Homotopy,
and Manifolds; Cohen, Bundles, Manifolds, and Homotopy.
Catalogue: ht-def-tensor-product-of-vector-bundles. -/
noncomputable def tensorFunctor : (Fin 2 → RealIsoCat.{u}) ⥤ RealIsoCat.{u} where
  obj X := mk (TensorProduct ℝ (X 0).of (X 1).of)
  map f := homMk (TensorProduct.congr (toLinearEquiv (f 0)) (toLinearEquiv (f 1)))
  map_id _ := by ext; rfl
  map_comp _ _ := by ext; rfl

end RealIsoCat
end FGModuleCat

open FGModuleCat RealIsoCat

namespace Bundle

variable {B : Type*} [TopologicalSpace B]

/-- A local coordinate system `(U, h)` read fibrewise: an open `U ⊆ B` and, for `b ∈ U`,
isomorphisms `h_b : V → W_b` of `𝒱` from the model fibre to the fibre over `b`.
Original citation: Milnor, Stasheff, Characteristic Classes, §3.
See more: Randal-Williams, Characteristic classes and K-theory, Definition 1.1.1.
Catalogue: ht-con-the-bundle-t-1-k. -/
structure LocalCoordSystem (V : RealIsoCat.{u}) (W : B → RealIsoCat.{u}) where
  /-- The open set `U`. -/
  baseSet : Set B
  /-- `U` is open. -/
  isOpen_baseSet : IsOpen baseSet
  /-- The isomorphism `h_b : V ≅ W_b` for `b ∈ U`. -/
  iso : ∀ b ∈ baseSet, V ⟶ W b

/-- The local coordinate systems of a Mathlib vector bundle `E` with model fibre `F`: those
coming from its linear local trivializations `e`, with `h_b = (e_b)⁻¹ : F ≅ E_b`.
Original citation: Milnor, Stasheff, Characteristic Classes, §3.
See more: Randal-Williams, Characteristic classes and K-theory, Definition 1.1.1.
Catalogue: ht-con-the-bundle-t-1-k. -/
def linearCoordSystems (F : Type u) [AddCommGroup F] [Module ℝ F] [FiniteDimensional ℝ F]
    [TopologicalSpace F] (E : B → Type u) [∀ b, AddCommGroup (E b)] [∀ b, Module ℝ (E b)]
    [∀ b, FiniteDimensional ℝ (E b)] [TopologicalSpace (TotalSpace F E)] :
    Set (LocalCoordSystem (mk F) fun b => mk (E b)) :=
  Set.range fun p : Σ' e : Trivialization F (π F E), e.IsLinear ℝ =>
    ⟨p.1.baseSet, p.1.open_baseSet, fun b hb => homMk (letI := p.2; p.1.linearEquivAt ℝ b hb).symm⟩

variable {k : ℕ} (T : (Fin k → RealIsoCat.{u}) ⥤ RealIsoCat.{u})

/-- The fibres `F_b = T(F_b ξ₁, …, F_b ξ_k)` of `T(ξ₁, …, ξ_k)`, `ξ b i` being `F_b(ξ_i)`.
Original citation: Milnor, Stasheff, Characteristic Classes, §3.
See more: Bauer, Characteristic classes in topology, geometry, and algebra, Proposition 2.4.8 and
proof.
Catalogue: ht-con-the-bundle-t-1-k. -/
abbrev FunctorBundle (ξ : B → Fin k → RealIsoCat.{u}) : B → Type u := fun b => (T.obj (ξ b)).of

/-- The model fibre `T(V₁, …, V_k)` of `T(ξ₁, …, ξ_k)`, `V_i` the model fibre of `ξ_i`.
Original citation: Milnor, Stasheff, Characteristic Classes, §3.
See more: Bauer, Characteristic classes in topology, geometry, and algebra, Proposition 2.4.8 and
proof.
Catalogue: ht-con-the-bundle-t-1-k. -/
abbrev FunctorModel (V : Fin k → RealIsoCat.{u}) : Type u := (T.obj V).of

/-- The model fibre carries its natural topology, the module topology.
Original citation: Milnor, Stasheff, Characteristic Classes, §3.
See more: Bauer, Characteristic classes in topology, geometry, and algebra, Proposition 2.4.8 and
proof.
Catalogue: ht-con-the-bundle-t-1-k. -/
instance (V : Fin k → RealIsoCat.{u}) : TopologicalSpace (FunctorModel T V) := moduleTopology ℝ _

variable {T} {V : Fin k → RealIsoCat.{u}} {ξ : B → Fin k → RealIsoCat.{u}}

/-- The chart `h : U × T(V₁, …, V_k) → π⁻¹(U)`, `(b, v) ↦ T(h₁_b, …, h_k_b) v`, of the local
coordinate systems `c i = (U_i, h_i)` of the `ξ_i`, `U = ⋂ U_i`.
Original citation: Milnor, Stasheff, Characteristic Classes, Theorem 3.6.
See more: Bauer, Characteristic classes in topology, geometry, and algebra, proof of Proposition
2.4.8; Cohen, Bundles, Homotopy, and Manifolds, Definition 2.3.
Catalogue: ht-con-the-bundle-t-1-k. -/
def functorChart (c : ∀ i, LocalCoordSystem (V i) fun b => ξ b i) :
    {b // ∀ i, b ∈ (c i).baseSet} × FunctorModel T V → TotalSpace (FunctorModel T V)
      (FunctorBundle T ξ) :=
  fun p => ⟨p.1, toLinearMap (T.map fun i => (c i).iso p.1 (p.1.2 i)) p.2⟩

variable (T) in
/-- The canonical topology on the total space of `T(ξ₁, …, ξ_k)`: the finest topology making
every chart `functorChart c` continuous, `c i` running over the admissible coordinate systems
`𝒜 i` of `ξ_i` (the topology of the lemma in the proof of Theorem 3.6).
Original citation: Milnor, Stasheff, Characteristic Classes, §3.
See more: Bauer, Characteristic classes in topology, geometry, and algebra, Proposition 2.4.8 and
proof.
Original citation: Milnor, Stasheff, Characteristic Classes, Theorem 3.6.
See more: Bauer, Characteristic classes in topology, geometry, and algebra, proof of Proposition
2.4.8; Cohen, Bundles, Homotopy, and Manifolds, Definition 2.3.
Catalogue: ht-con-the-bundle-t-1-k. -/
@[instance_reducible]
def functorBundleTopology (𝒜 : ∀ i, Set (LocalCoordSystem (V i) fun b => ξ b i)) :
    TopologicalSpace (TotalSpace (FunctorModel T V) (FunctorBundle T ξ)) :=
  ⨆ (c : ∀ i, LocalCoordSystem (V i) fun b => ξ b i) (_ : ∀ i, c i ∈ 𝒜 i),
    .coinduced (functorChart c) inferInstance

/-- `T(ξ₁, …, ξ_k)` for Mathlib vector bundles `E i` with model fibres `F i`, charted by all
their linear local trivializations.
Original citation: Milnor, Stasheff, Characteristic Classes, §3.
See more: Bauer, Characteristic classes in topology, geometry, and algebra, Proposition 2.4.8 and
proof.
Catalogue: ht-con-the-bundle-t-1-k. -/
instance {F : Fin k → Type u} [∀ i, AddCommGroup (F i)] [∀ i, Module ℝ (F i)]
    [∀ i, FiniteDimensional ℝ (F i)] [∀ i, TopologicalSpace (F i)] {E : Fin k → B → Type u}
    [∀ i b, AddCommGroup (E i b)] [∀ i b, Module ℝ (E i b)] [∀ i b, FiniteDimensional ℝ (E i b)]
    [∀ i, TopologicalSpace (TotalSpace (F i) (E i))] :
    TopologicalSpace (TotalSpace (FunctorModel T fun i => mk (F i))
      (FunctorBundle T fun b i => mk (E i b))) :=
  functorBundleTopology T fun i => linearCoordSystems (F i) (E i)

variable (F : Type u) [AddCommGroup F] [Module ℝ F] [FiniteDimensional ℝ F] [TopologicalSpace F]
  (E : B → Type u) [∀ b, AddCommGroup (E b)] [∀ b, Module ℝ (E b)] [∀ b, FiniteDimensional ℝ (E b)]
  [TopologicalSpace (TotalSpace F E)]

/-- The dual bundle `ξ*` of `ξ = (E, F)`: the functor bundle of the duality functor, fibre
`Hom(F_b ξ, ℝ)`, model `Hom(F, ℝ)`, topology the `k = 1` instance above.
Original citation: Milnor, Stasheff, Characteristic Classes, §3.
See more: Bauer, Characteristic classes in topology, geometry, and algebra; Cohen, Bundles, Homotopy,
and Manifolds; Cohen, Bundles, Manifolds, and Homotopy.
Catalogue: ht-def-dual-vector-bundle-2. -/
abbrev DualBundle : B → Type u :=
  FunctorBundle (Pi.eval (fun _ : Fin 1 => RealIsoCat.{u}) 0 ⋙ dualFunctor) fun b _ => mk (E b)

/-- The total space of `ξ*`, spelled with its natural model fibre `Hom(F, ℝ)`, carries the
canonical topology of the functor bundle charted by the linear local trivializations of `ξ`
(definitionally the `k = 1` instance above).
Original citation: Milnor, Stasheff, Characteristic Classes, §3.
See more: Bauer, Characteristic classes in topology, geometry, and algebra; Cohen, Bundles, Homotopy,
and Manifolds; Cohen, Bundles, Manifolds, and Homotopy.
Catalogue: ht-def-dual-vector-bundle-2. -/
noncomputable instance : TopologicalSpace (TotalSpace (Module.Dual ℝ F) (DualBundle E)) :=
  functorBundleTopology (Pi.eval (fun _ : Fin 1 => RealIsoCat.{u}) 0 ⋙ dualFunctor)
    (V := fun _ => mk F) fun _ => linearCoordSystems F E

variable (F' : Type u) [AddCommGroup F'] [Module ℝ F'] [FiniteDimensional ℝ F']
  [TopologicalSpace F'] (E' : B → Type u) [∀ b, AddCommGroup (E' b)] [∀ b, Module ℝ (E' b)]
  [∀ b, FiniteDimensional ℝ (E' b)] [TopologicalSpace (TotalSpace F' E')]

/-- The tensor product `ξ ⊗ η` of `ξ = (E, F)` and `η = (E', F')` over the same base: the
functor bundle of `(V, W) ↦ V ⊗ W`, fibre `F_b ξ ⊗ F_b η` over `b`, model fibre `F ⊗ F'`.
Original citation: Milnor, Stasheff, Characteristic Classes, §3.
See more: Bauer, Characteristic classes in topology, geometry, and algebra; Cohen, Bundles, Homotopy,
and Manifolds; Cohen, Bundles, Manifolds, and Homotopy.
Catalogue: ht-def-tensor-product-of-vector-bundles. -/
abbrev TensorBundle : B → Type u := FunctorBundle tensorFunctor fun b => ![mk (E b), mk (E' b)]

/-- The total space of `ξ ⊗ η` carries the canonical topology of the functor bundle, charted by
pairs of linear local trivializations of `ξ` and `η`.
Original citation: Milnor, Stasheff, Characteristic Classes, §3.
See more: Bauer, Characteristic classes in topology, geometry, and algebra; Cohen, Bundles, Homotopy,
and Manifolds; Cohen, Bundles, Manifolds, and Homotopy.
Catalogue: ht-def-tensor-product-of-vector-bundles. -/
noncomputable instance : TopologicalSpace (TotalSpace (FunctorModel tensorFunctor ![mk F, mk F'])
    (TensorBundle E E')) :=
  functorBundleTopology tensorFunctor
    (Fin.cons (linearCoordSystems F E) (Fin.cons (linearCoordSystems F' E') finZeroElim))

/-- The total space of `ξ ⊗ η`, spelled with its natural model fibre `F ⊗ F'`, carries the same
canonical topology (definitionally the instance above).
Original citation: Milnor, Stasheff, Characteristic Classes, §3.
See more: Bauer, Characteristic classes in topology, geometry, and algebra; Cohen, Bundles, Homotopy,
and Manifolds; Cohen, Bundles, Manifolds, and Homotopy.
Catalogue: ht-def-tensor-product-of-vector-bundles. -/
noncomputable instance : TopologicalSpace (TotalSpace (TensorProduct ℝ F F') (TensorBundle E E')) :=
  functorBundleTopology tensorFunctor (V := ![mk F, mk F'])
    (Fin.cons (linearCoordSystems F E) (Fin.cons (linearCoordSystems F' E') finZeroElim))

end Bundle
