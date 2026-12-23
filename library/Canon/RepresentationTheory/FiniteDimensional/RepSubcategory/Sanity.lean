import Canon.RepresentationTheory.FiniteDimensional.RepSubcategory
import Mathlib.CategoryTheory.Linear.LinearFunctor
import Mathlib.CategoryTheory.Monoidal.Linear
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Finsupp.VectorSpace
import Mathlib.RepresentationTheory.FDRep
import Mathlib.RepresentationTheory.Maschke
import Mathlib.RepresentationTheory.Rep.Iso
import Mathlib.RingTheory.Finiteness.Cardinality

/-!
# Checks on the category of finite-dimensional representations

The category has objects of every dimension and the regular representation of every finite group,
omits the infinite-dimensional ones, has finite-dimensional spaces of morphisms computed in
`Rep k G`, a bilinear tensor product multiplying dimensions, and split monomorphisms when the
order of the group is invertible.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory

namespace RepSubcategorySanity

variable (k : Type u) [Field k] (G : Type u) [Group G]

/-- `Rep(G)` is `k`-linear: a scalar multiple of a morphism multiplies each value by the scalar. -/
theorem finDim_smul_apply {V W : Rep.FinDim k G} (c : k) (f : V ⟶ W) (x : V.obj) :
    (c • f).hom.hom x = c • f.hom.hom x := rfl

/-- `Rep(G)` is semisimple when `|G|` is invertible in `k`: a monomorphism of finite-dimensional
representations has a retraction by a map of representations, so each subobject is a direct
summand. -/
theorem finDim_exists_retraction [Finite G] [NeZero (Nat.card G : k)] {V W : Rep.FinDim k G}
    (f : V ⟶ W) [Mono f.hom] : ∃ r : W ⟶ V, f ≫ r = 𝟙 V := by
  let F : Rep.{u} k G ⥤ ModuleCat (MonoidAlgebra k G) := Rep.equivalenceModuleMonoidAlgebra.functor
  have : Mono (F.map f.hom) := inferInstance
  obtain ⟨g, hg⟩ := MonoidAlgebra.exists_leftInverse_of_injective (F.map f.hom).hom
    (LinearMap.ker_eq_bot.2 ((ModuleCat.mono_iff_injective _).1 inferInstance))
  refine ⟨(Rep.finiteDimensional k G).fullyFaithfulι.preimage (F.preimage (ModuleCat.ofHom g)), ?_⟩
  apply (Rep.finiteDimensional k G).fullyFaithfulι.map_injective
  refine F.map_injective ?_
  refine (F.map_comp _ _).trans ?_
  refine (congrArg (F.map f.hom ≫ ·) (F.map_preimage (ModuleCat.ofHom g))).trans ?_
  refine Eq.trans ?_ (F.map_id V.obj).symm
  exact ModuleCat.hom_ext hg

/-- Every morphism space of `Rep(G)` is a finite-dimensional `k`-vector space. -/
theorem finite_hom_finDim (V W : Rep.FinDim k G) : Module.Finite k (V ⟶ W) := by
  have : Module.Finite k V.obj.V := V.property
  have : Module.Finite k W.obj.V := W.property
  let φ : (V ⟶ W) →ₗ[k] (V.obj.V →ₗ[k] W.obj.V) :=
    { toFun := fun f => f.hom.hom.toLinearMap
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact Module.Finite.of_injective φ
    fun f g h => ObjectProperty.hom_ext _ (Rep.hom_ext (Representation.IntertwiningMap.ext h))

/-- A morphism of `Rep(G)` is exactly a morphism of `Repr(G)`, with the same `k`-linear structure. -/
theorem exists_linearEquiv_hom_finDim (V W : Rep.FinDim k G) :
    ∃ e : (V ⟶ W) ≃ₗ[k] (V.obj ⟶ W.obj), ∀ f, e f = f.hom :=
  ⟨{ toFun := fun f => f.hom
     map_add' := fun _ _ => rfl
     map_smul' := fun _ _ => rfl
     invFun := ObjectProperty.homMk
     left_inv := fun _ => rfl
     right_inv := fun _ => rfl }, fun _ => rfl⟩

/-- `Rep(G)` is `k`-linear monoidal: `⊗` multiplies dimensions, the unit has dimension one, and
`⊗` is `k`-bilinear on morphisms. -/
theorem finrank_tensor_finDim (V W : Rep.FinDim k G) :
    Module.finrank k (V ⊗ W).obj.V = Module.finrank k V.obj.V * Module.finrank k W.obj.V ∧
      Module.finrank k (𝟙_ (Rep.FinDim k G)).obj.V = 1 ∧
      ∀ {V' W' : Rep.FinDim k G} (c : k) (f : V ⟶ V') (g : W ⟶ W'),
        (c • f) ⊗ₘ g = c • (f ⊗ₘ g) ∧ f ⊗ₘ (c • g) = c • (f ⊗ₘ g) := by
  have : Module.Finite k V.obj.V := V.property
  have : Module.Finite k W.obj.V := W.property
  refine ⟨Module.finrank_tensorProduct, Module.finrank_self k, fun c f g => ⟨?_, ?_⟩⟩
  · simp [MonoidalCategory.tensorHom_def]
  · simp [MonoidalCategory.tensorHom_def]

/-- Every dimension occurs, zero included. -/
theorem exists_finDim_finrank (n : ℕ) :
    ∃ V : Rep.FinDim k G, Module.finrank k V.obj.V = n :=
  ⟨⟨Rep.trivial k G (ULift.{u} (Fin n) → k), inferInstanceAs (Module.Finite k (ULift (Fin n) → k))⟩,
    by
      change Module.finrank k (ULift.{u} (Fin n) → k) = n
      simp⟩

/-- No object of `Rep(G)` is the trivial representation on `k^{(ℕ)}`, up to isomorphism in
`Repr(G)`. -/
theorem isEmpty_finDim_iso_finsupp (V : Rep.FinDim k G) :
    IsEmpty (V.toRep ≅ Rep.trivial k G (ℕ →₀ k)) := by
  refine ⟨fun e => ?_⟩
  have : Module.Finite k V.obj.V := V.property
  have : Module.Finite k (ℕ →₀ k) := Module.Finite.equiv
    ({ toLinearMap := e.hom.hom.toLinearMap
       invFun := e.inv.hom
       left_inv := fun v => congrArg (fun f => f.hom v) e.hom_inv_id
       right_inv := fun v => congrArg (fun f => f.hom v) e.inv_hom_id } :
      V.obj.V ≃ₗ[k] (ℕ →₀ k))
  have : Finite ℕ := Module.Finite.finite_basis (Finsupp.basisSingleOne : Module.Basis ℕ k (ℕ →₀ k))
  exact not_finite ℕ

/-- The left regular representation is finite-dimensional exactly for a finite group. -/
theorem finiteDimensional_leftRegular_iff :
    Rep.finiteDimensional k G (Rep.leftRegular k G) ↔ Finite G :=
  ⟨fun h => by
    have : Module.Finite k (MonoidAlgebra k G) := h
    exact Module.Finite.finite_basis (MonoidAlgebra.basis G k),
   fun h => inferInstanceAs (Module.Finite k (MonoidAlgebra k G))⟩

/-- For a finite group some object is the left regular representation, on which a non-trivial
element acts non-trivially. -/
theorem exists_finDim_iso_leftRegular [Finite G] :
    ∃ V : Rep.FinDim k G, Nonempty (V.toRep ≅ Rep.leftRegular k G) :=
  ⟨⟨Rep.leftRegular k G, (finiteDimensional_leftRegular_iff k G).2 ‹_›⟩, ⟨Iso.refl _⟩⟩

/-- Finite dimension passes along isomorphisms of representations. -/
theorem finiteDimensional_of_iso {V W : Rep.{u} k G} (e : V ≅ W)
    (h : Rep.finiteDimensional k G V) : Rep.finiteDimensional k G W := by
  have : Module.Finite k V.V := h
  exact Module.Finite.of_surjective e.hom.hom.toLinearMap fun w =>
    ⟨e.inv.hom w, congrArg (fun f => f.hom w) e.inv_hom_id⟩

/-- The objects of `Rep(G)` are, up to isomorphism, the representations underlying Mathlib's
`FDRep k G`. -/
theorem exists_finDim_iso_iff_exists_fdRep_iso (M : Rep.{u} k G) :
    (∃ V : Rep.FinDim k G, Nonempty (V.toRep ≅ M)) ↔
      ∃ W : FDRep k G, Nonempty ((forget₂ (FDRep k G) (Rep k G)).obj W ≅ M) := by
  constructor
  · rintro ⟨V, ⟨e⟩⟩
    have : Module.Finite k V.obj.V := V.property
    exact ⟨FDRep.of V.obj.ρ, ⟨e⟩⟩
  · rintro ⟨W, ⟨e⟩⟩
    exact ⟨⟨(forget₂ (FDRep k G) (Rep k G)).obj W, inferInstanceAs (Module.Finite k W.V)⟩, ⟨e⟩⟩

/-- `Rep(G)` is equivalent to Mathlib's category `FDRep k G`, as a category over `Repr(G)`. -/
theorem exists_equivalence_fdRep :
    ∃ e : FDRep k G ≌ Rep.FinDim k G,
      e.functor ⋙ (Rep.finiteDimensional k G).ι = forget₂ (FDRep k G) (Rep k G) := by
  have h (W : FDRep k G) : Rep.finiteDimensional k G ((forget₂ (FDRep k G) (Rep k G)).obj W) :=
    inferInstanceAs (Module.Finite k W.V)
  have : ((Rep.finiteDimensional k G).lift _ h).EssSurj := ⟨fun V => by
    have : Module.Finite k V.obj.V := V.property
    exact ⟨FDRep.of V.obj.ρ, ⟨(Rep.finiteDimensional k G).fullyFaithfulι.preimageIso
      (Iso.refl V.obj)⟩⟩⟩
  have : ((Rep.finiteDimensional k G).lift _ h).IsEquivalence := { }
  exact ⟨((Rep.finiteDimensional k G).lift _ h).asEquivalence, rfl⟩

end RepSubcategorySanity

end
