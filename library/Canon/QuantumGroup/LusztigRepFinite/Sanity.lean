/-
Tests for the subcategory of the finitely generated objects of `Rep_q(G)`.
-/
import Canon.QuantumGroup.LusztigRepFinite
import Canon.QuantumGroup.LusztigRepTensor
import Canon.Lemmas.QuantumGroup.LusztigRep.Examples
import Mathlib.CategoryTheory.Monoidal.Rigid.Basic

/-!
# Tests for `QuantumGroup.FGLusztigRep`

* Objects: an object of `Rep_q(G)` is one of `Rep_q^fd(G)` exactly when its module is finitely
  generated; the characters of rank one, among them the trivial object, and the Weyl modules in
  rank one are; the trivial action on a free module of infinite rank is not; the module `ℤ / 2`
  with the trivial action is one over `ℤ`.
* Morphisms: those of `Rep_q(G)`; the inclusion is full and faithful.
* The tensor product of two finitely generated objects is finitely generated.
* Comparison with the objects that are free of finite rank: every object of
  `QuantumGroup.FreeLusztigRep` is one of `Rep_q^fd(G)`; over a field the converse holds, and over
  `ℤ` it fails for `ℤ / 2`, which has no right dual in `Rep_q(G)`.
-/

namespace QuantumGroup

namespace FGLusztigRep

universe u

open CategoryTheory MonoidalCategory TensorProduct

section Objects

variable {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] (G : ReductiveDatum I Λ) (k : Type u) [CommRing k] (q : kˣ)

/-- An object of `Rep_q(G)` is an object of `Rep_q^fd(G)` exactly when its module is finitely
generated. -/
theorem exists_obj_eq_iff (V : LusztigRep G k q) :
    (∃ W : FGLusztigRep G k q, W.obj = V) ↔ Module.Finite k V.V :=
  ⟨fun ⟨W, hW⟩ => hW ▸ W.property, fun h => ⟨⟨V, h⟩, rfl⟩⟩

/-- The objects of rank one of the characters of `G`, among them the trivial object, are
objects of `Rep_q^fd(G)`. -/
theorem exists_obj_eq_ofCharacter {x : Λ} (hx : ∀ i, G.coroot i x = 0) :
    ∃ V : FGLusztigRep G k q, V.obj = LusztigRep.ofCharacter G k q hx k :=
  ⟨⟨LusztigRep.ofCharacter G k q hx k, inferInstanceAs (Module.Finite k k)⟩, rfl⟩

/-- The Weyl modules in rank one are objects of `Rep_q^fd(G)`. -/
theorem exists_obj_eq_weyl [Unique I] (lam : Λ) (n : ℕ) (hn : G.coroot default lam = (n : ℤ)) :
    ∃ V : FGLusztigRep G k q, V.obj = LusztigRep.weyl G k q lam n hn :=
  ⟨⟨LusztigRep.weyl G k q lam n hn, inferInstanceAs (Module.Finite k (Fin (n + 1) → k))⟩, rfl⟩

/-- A free module of infinite rank with the trivial action is not an object of
`Rep_q^fd(G)`. -/
theorem not_exists_obj_eq_ofCharacter_finsupp [Nontrivial k] :
    ¬ ∃ V : FGLusztigRep G k q,
      V.obj = LusztigRep.ofCharacter G k q (x := 0) (fun _ => map_zero _) (ℕ →₀ k) := by
  rintro ⟨V, hV⟩
  have h1 : Module.Finite k
      (LusztigRep.ofCharacter G k q (x := 0) (fun _ => map_zero _) (ℕ →₀ k)).V :=
    hV ▸ V.property
  have h : Module.Finite k (ℕ →₀ k) := h1
  have : Finite ℕ := Module.Finite.finite_basis (Finsupp.basisSingleOne (R := k))
  exact not_finite ℕ

/-- Over `ℤ` the module `ℤ / 2` with the trivial action is an object of `Rep_q^fd(G)`: a
finitely generated object need not be projective. -/
theorem exists_obj_eq_ofCharacter_zmod :
    ∃ V : FGLusztigRep G ℤ 1,
      V.obj = LusztigRep.ofCharacter G ℤ 1 (x := 0) (fun _ => map_zero _) (ZMod 2) :=
  ⟨⟨LusztigRep.ofCharacter G ℤ 1 (x := 0) (fun _ => map_zero _) (ZMod 2),
    inferInstanceAs (Module.Finite ℤ (ZMod 2))⟩, rfl⟩

end Objects

section Morphisms

variable {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {k : Type u} [CommRing k] {q : kˣ}

/-- The morphisms of `Rep_q^fd(G)` between two objects are the morphisms of `Rep_q(G)` between
them. -/
theorem bijective_hom (X Y : FGLusztigRep G k q) :
    Function.Bijective fun f : X ⟶ Y => f.hom :=
  ⟨fun _ _ h => ObjectProperty.hom_ext _ h, fun g => ⟨ObjectProperty.homMk g, rfl⟩⟩

/-- A morphism of `Rep_q^fd(G)` is a linear map that commutes with the action of the quantum
group and preserves the degrees. -/
theorem hom_apply_rho_and_mem_weight {X Y : FGLusztigRep G k q} (f : X ⟶ Y)
    (a : RestrictedUq G.latticeDatum k q) (v : X.obj.V) :
    f.hom.1 (X.obj.ρ a v) = Y.obj.ρ a (f.hom.1 v) ∧
      ∀ x, v ∈ X.obj.weight x → f.hom.1 v ∈ Y.obj.weight x :=
  ⟨LinearMap.congr_fun (f.hom.2.1 a) v, fun x hv => f.hom.2.2 x v hv⟩

/-- The inclusion of `Rep_q^fd(G)` into `Rep_q(G)` is full and faithful. -/
theorem full_and_faithful_ι :
    (ObjectProperty.ι fun V : LusztigRep G k q => Module.Finite k V.V).Full ∧
      (ObjectProperty.ι fun V : LusztigRep G k q => Module.Finite k V.V).Faithful :=
  ⟨inferInstance, inferInstance⟩

/-- The tensor product of two finitely generated objects of `Rep_q(G)` is finitely
generated. -/
theorem exists_obj_eq_tensorObj (X Y : FGLusztigRep G k q) :
    ∃ Z : FGLusztigRep G k q, Z.obj = LusztigRep.tensorObj X.obj Y.obj :=
  ⟨⟨LusztigRep.tensorObj X.obj Y.obj,
    inferInstanceAs (Module.Finite k (X.obj.V ⊗[k] Y.obj.V))⟩, rfl⟩

end Morphisms

section Free

variable {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] (G : ReductiveDatum I Λ)

/-- Every object of `Rep_q(G)` that is free of finite rank is an object of `Rep_q^fd(G)`. -/
theorem exists_obj_eq_obj (k : Type u) [CommRing k] (q : kˣ) (V : FreeLusztigRep G k q) :
    ∃ W : FGLusztigRep G k q, W.obj = V.obj :=
  ⟨⟨V.obj, V.property.1⟩, rfl⟩

/-- Over a field the objects of `Rep_q^fd(G)` are the objects of `Rep_q(G)` that are free of
finite rank: the two subcategories have the same objects. -/
theorem exists_obj_eq_obj_of_field (K : Type u) [Field K] (q : Kˣ) (W : FGLusztigRep G K q) :
    ∃ V : FreeLusztigRep G K q, V.obj = W.obj :=
  ⟨⟨W.obj, W.property, inferInstance⟩, rfl⟩

/-- Over `ℤ` the object `ℤ / 2` of `Rep_q^fd(G)` is not free of finite rank: it is not even
projective. -/
theorem not_exists_obj_eq_ofCharacter_zmod :
    ¬ ∃ V : FreeLusztigRep G ℤ 1,
      V.obj = LusztigRep.ofCharacter G ℤ 1 (x := 0) (fun _ => map_zero _) (ZMod 2) := by
  rintro ⟨⟨V, hV1, hV2⟩, hV⟩
  change V = _ at hV
  subst hV
  have h1 : Module.Free ℤ (ZMod 2) := hV2
  have h2 : Module.Projective ℤ (ZMod 2) := Module.Projective.of_free
  obtain ⟨s, hs⟩ := h2.out
  have h3 : (2 : ℤ) • s 1 = 0 := by
    rw [← map_smul, show (2 : ℤ) • (1 : ZMod 2) = 0 from by decide, map_zero]
  have h4 : s 1 = 0 := (smul_eq_zero.mp h3).resolve_left (by decide)
  have h5 := hs 1
  rw [h4, map_zero] at h5
  exact absurd h5 (by decide)

/-- Over `ℤ` the object `ℤ / 2` of `Rep_q^fd(G)` has no right dual in `Rep_q(G)`: an evaluation
`Y ⊗ ℤ / 2 → ℤ` vanishes, as its source is killed by `2`, and then so does the identity of
`ℤ / 2`. -/
theorem isEmpty_exactPairing_ofCharacter_zmod (Y : LusztigRep G ℤ 1) :
    IsEmpty (ExactPairing
      (LusztigRep.ofCharacter G ℤ 1 (x := 0) (fun _ => map_zero _) (ZMod 2)) Y) := by
  refine ⟨fun P => ?_⟩
  have h2 : 𝟙 (LusztigRep.ofCharacter G ℤ 1 (x := 0) (fun _ => map_zero _) (ZMod 2)) +
      𝟙 (LusztigRep.ofCharacter G ℤ 1 (x := 0) (fun _ => map_zero _) (ZMod 2)) = 0 := by
    refine LusztigRep.hom_ext (DFunLike.ext _ _ fun x => ?_)
    exact @CharTwo.add_self_eq_zero (ZMod 2) _ _ x
  have hev2 : P.evaluation' + P.evaluation' = 0 := by
    have h := MonoidalPreadditive.whiskerLeft_add (X := Y) (𝟙 _) (𝟙 _) ▸
      congrArg (fun f => Y ◁ f ≫ P.evaluation') h2
    rwa [MonoidalCategory.whiskerLeft_id, Preadditive.add_comp, Category.id_comp,
      MonoidalPreadditive.whiskerLeft_zero, Limits.zero_comp] at h
  have hev : P.evaluation' = 0 := by
    refine LusztigRep.hom_ext (DFunLike.ext _ _ fun t => ?_)
    have h3 : P.evaluation'.1 t + P.evaluation'.1 t = 0 := congrArg (fun f => f.1 t) hev2
    have h5 : ∀ z : ℤ, z + z = 0 → z = 0 := fun z hz => by omega
    exact h5 _ h3
  have hz := P.evaluation_coevaluation'
  rw [hev, MonoidalPreadditive.whiskerLeft_zero, Limits.comp_zero, Limits.comp_zero] at hz
  have h1 : 𝟙 (LusztigRep.ofCharacter G ℤ 1 (x := 0) (fun _ => map_zero _) (ZMod 2)) = 0 := by
    have h := congrArg (fun f => (λ_ _).inv ≫ f ≫ (ρ_ _).hom) hz
    simpa using h.symm
  have h4 : (1 : ZMod 2) = 0 := congrArg (fun f => f.1 (1 : ZMod 2)) h1
  exact absurd h4 (by decide)

end Free

end FGLusztigRep

end QuantumGroup
