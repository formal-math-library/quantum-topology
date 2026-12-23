/-
Tests of field theories on linked bordisms.
-/
import Canon.Published2.LinkedBordism.FieldTheory
import Canon.Bordism.ExtendedTQFT
import Canon.Published2.LinkedBordism.Sanity

/-!
# Tests of field theories on linked bordisms

* Over the complex numbers these are the topological quantum field theories with framed links of
  `BordismB.ExtendedLinkTQFT` whose spaces have finite dimension: the two structures are turned into
  each other.
* Over every commutative ring there is, for every scalar `c`, the theory in which each component of
  the link multiplies by `c`; so the links are not determined by the bordisms.
* A closed linked bordism has a number, which depends only on its class, and the numbers of
  composites are products.
* The module of the empty surface is the ring, so no theory has all its modules zero, nor all its
  maps.
-/

namespace Published2.LinkedFieldTheory

open scoped Manifold ContDiff TensorProduct
open BordismB Skein LinkedBordism

universe u

section Complex

variable {V : ExtendedSurface → Type*} [∀ S, AddCommGroup (V S)] [∀ S, Module ℂ (V S)]

/-- The disjoint union of two extended bordisms, with the union of two links in it, has the tensor
product of the two maps. -/
private theorem map_mk_sum (Z : LinkedFieldTheory ℂ V) {S S' T T' : ExtendedSurface}
    (W : ExtendedBordismB S T) (L : FramedLink (𝓡∂ (2 + 1)) W.toBordismB.carrier)
    (W' : ExtendedBordismB S' T') (L' : FramedLink (𝓡∂ (2 + 1)) W'.toBordismB.carrier)
    (L'' : FramedLink (𝓡∂ (2 + 1)) (W.sum W').toBordismB.carrier)
    (h : (L'' : Set (W.sum W').toBordismB.carrier) =
      Sum.inl '' (L : Set W.toBordismB.carrier) ∪ Sum.inr '' (L' : Set W'.toBordismB.carrier))
    (x : V S) (y : V S') :
    Z.map ⟨W.sum W', L''⟩ (Z.tensor S S' (x ⊗ₜ[ℂ] y)) =
      Z.tensor T T' (Z.map ⟨W, L⟩ x ⊗ₜ[ℂ] Z.map ⟨W', L'⟩ y) := by
  obtain rfl : L'' = (LinkedBordism.sum ⟨W, L⟩ ⟨W', L'⟩).link := FramedLink.ext h
  exact Z.map_sum ⟨W, L⟩ ⟨W', L'⟩ x y

/-- A field theory on linked bordisms over the complex numbers is a theory with framed links. -/
noncomputable def toExtendedLinkTQFT (Z : LinkedFieldTheory ℂ V) : ExtendedLinkTQFT V where
  map W := Z.map ⟨W, ∅⟩
  tensor := Z.tensor
  unit := Z.unit
  map_congr W W' ψ hψ hin hout hw := Z.map_congr ⟨hw, ψ, hψ, hin, hout, Set.image_empty ψ⟩
  map_gluing W₁ W₂ X j₁ j₂ h := by
    rw [← Z.map_comp]
    refine Z.map_congr (isEquivalent_comp (W₁ := ⟨W₁, ∅⟩) (W₂ := ⟨W₂, ∅⟩) h ?_)
    exact ((congrArg₂ (· ∪ ·) (Set.image_empty j₁) (Set.image_empty j₂)).trans
      (Set.union_empty _)).symm
  map_cylinder S := Z.map_cylinder S
  map_sum W W' x y := map_mk_sum Z W ∅ W' ∅ ∅ ((congrArg₂ (· ∪ ·) (Set.image_empty Sum.inl)
    (Set.image_empty Sum.inr)).trans (Set.union_empty _)).symm x y
  map_associator := Z.map_associator
  map_leftUnitor := Z.map_leftUnitor
  map_rightUnitor := Z.map_rightUnitor
  map_braiding := Z.map_braiding
  linkMap W L := Z.map ⟨W, L⟩
  linkMap_empty _ := rfl
  linkMap_congr W W' L L' ψ hψ hin hout hw hL :=
    Z.map_congr ⟨hw, ψ, hψ, hin, hout, hL.symm⟩
  linkMap_gluing W₁ L₁ W₂ L₂ X L j₁ j₂ h hL := by
    rw [← Z.map_comp]
    exact Z.map_congr (isEquivalent_comp (W₁ := ⟨W₁, L₁⟩) (W₂ := ⟨W₂, L₂⟩) h hL)
  linkMap_sum W L W' L' L'' hL'' x y := map_mk_sum Z W L W' L' L'' hL'' x y

/-- A theory with framed links whose spaces have finite dimension is a field theory on linked
bordisms. -/
noncomputable def ofExtendedLinkTQFT (Z : ExtendedLinkTQFT V)
    (h : ∀ S, Module.Finite ℂ (V S)) : LinkedFieldTheory ℂ V where
  finite := h
  map W := Z.linkMap W.toExtendedBordismB W.link
  tensor := Z.tensor
  unit := Z.unit
  map_congr := fun ⟨hw, ψ, hψ, hin, hout, hL⟩ =>
    Z.linkMap_congr _ _ _ _ ψ hψ hin hout hw hL.symm
  map_comp W₁ W₂ := Z.linkMap_gluing _ _ _ _ _ _ _ _ (isGluing_comp W₁ W₂) rfl
  map_cylinder S := (Z.linkMap_empty _).trans (Z.map_cylinder S)
  map_sum _ _ x y := Z.linkMap_sum _ _ _ _ _ rfl x y
  map_associator S S' S'' x y z :=
    (LinearMap.congr_fun (Z.linkMap_empty _) _).trans (Z.map_associator S S' S'' x y z)
  map_leftUnitor S v x :=
    (LinearMap.congr_fun (Z.linkMap_empty _) _).trans (Z.map_leftUnitor S v x)
  map_rightUnitor S x v :=
    (LinearMap.congr_fun (Z.linkMap_empty _) _).trans (Z.map_rightUnitor S x v)
  map_braiding S S' x y :=
    (LinearMap.congr_fun (Z.linkMap_empty _) _).trans (Z.map_braiding S S' x y)

/-- **Over the complex numbers a field theory on linked bordisms is a theory with framed links**
whose spaces have finite dimension: going there and back changes nothing. -/
theorem ofExtendedLinkTQFT_toExtendedLinkTQFT (Z : LinkedFieldTheory ℂ V) :
    ofExtendedLinkTQFT Z.toExtendedLinkTQFT Z.finite = Z :=
  rfl

/-- The other way around: a theory with framed links is recovered from its field theory on linked
bordisms. -/
theorem toExtendedLinkTQFT_ofExtendedLinkTQFT (Z : ExtendedLinkTQFT V)
    (h : ∀ S, Module.Finite ℂ (V S)) : (ofExtendedLinkTQFT Z h).toExtendedLinkTQFT = Z := by
  obtain ⟨⟨m, t, u, _, _, _, _, _, _, _, _⟩, l, hl, _, _, _⟩ := Z
  have hm : @m = fun {_ _} W => l W ∅ := by
    funext S S' W
    exact (hl W).symm
  subst hm
  rfl

end Complex

section Ring

variable {k : Type u} [CommRing k]

/-- A mapping cylinder contains no link, so that counting the components of links does not change a
vector. -/
private theorem pow_mappingCylinder (c : k) {M N : ExtendedSurface}
    (f : M.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ N.surface.carrier)
    (hf : M.surface.orientation.Preserves N.surface.orientation f) (x : k) :
    (c ^ (mappingCylinder f hf).link.numComponentsB • LinearMap.id : k →ₗ[k] k) x = x := by
  have h : (mappingCylinder f hf).link.numComponentsB = 0 := FramedLink.numComponents_empty
  rw [h, pow_zero, one_smul, LinearMap.id_apply]

/-- The theory on lines in which every component of the link multiplies by `c`. -/
noncomputable def countLinks (c : k) : LinkedFieldTheory k fun _ : ExtendedSurface => k where
  finite _ := inferInstance
  map W := c ^ W.link.numComponentsB • LinearMap.id
  tensor _ _ := TensorProduct.lid k k
  unit := LinearEquiv.refl k k
  map_congr h := by rw [h.numComponentsB_eq]
  map_comp W₁ W₂ := by
    rw [numComponentsB_comp, pow_add, LinearMap.comp_smul, LinearMap.smul_comp, smul_smul]
    rfl
  map_cylinder S := LinearMap.ext fun x => pow_mappingCylinder c _ _ x
  map_sum W W' x y := by
    rw [numComponentsB_sum, pow_add]
    simp only [LinearMap.smul_apply, LinearMap.id_apply, TensorProduct.lid_tmul, smul_eq_mul]
    ring
  map_associator S S' S'' x y z := (pow_mappingCylinder c _ _ _).trans (by simp [mul_assoc])
  map_leftUnitor S v x := (pow_mappingCylinder c _ _ _).trans (by simp)
  map_rightUnitor S x v := (pow_mappingCylinder c _ _ _).trans (by simp [mul_comm])
  map_braiding S S' x y := (pow_mappingCylinder c _ _ _).trans (by simp [mul_comm])

/-- There is a field theory on linked bordisms over the integers whose modules are lines. -/
theorem nonempty_int : Nonempty (LinkedFieldTheory ℤ fun _ : ExtendedSurface => ℤ) :=
  ⟨countLinks 1⟩

/-- In this theory the 3-sphere with a link of `n` components acts by `c ^ n`, whatever the
weight. -/
theorem countLinks_map_linkedSphere (c : k) (n : ℤ)
    (L : FramedLink (𝓡∂ (2 + 1)) (BordismB.sphere 2).carrier) (x : k) :
    (countLinks c).map (linkedSphere n L) x = c ^ L.numComponentsB * x :=
  rfl

/-- **The links count**: two theories over the integers agree on all linked bordisms without links
and differ on a 3-sphere with a link. -/
theorem exists_countLinks_ne :
    (∀ {S S' : ExtendedSurface} (W : ExtendedBordismB S S'),
      (countLinks (1 : ℤ)).map ⟨W, ∅⟩ = (countLinks (2 : ℤ)).map ⟨W, ∅⟩) ∧
    ∃ L, (countLinks (1 : ℤ)).map (linkedSphere 0 L) ≠ (countLinks (2 : ℤ)).map (linkedSphere 0 L) := by
  refine ⟨fun W => ?_, ?_⟩
  · have h : (⟨W, ∅⟩ : LinkedBordism _ _).link.numComponentsB = 0 := FramedLink.numComponents_empty
    show (1 : ℤ) ^ _ • LinearMap.id = (2 : ℤ) ^ _ • LinearMap.id
    rw [h, pow_zero, pow_zero]
  · obtain ⟨L, hL⟩ := exists_numComponentsB_eq_one
    refine ⟨L, fun h => ?_⟩
    have h1 := LinearMap.congr_fun h 1
    rw [countLinks_map_linkedSphere, countLinks_map_linkedSphere, hL] at h1
    norm_num at h1

variable {V : ExtendedSurface → Type*} [∀ S, AddCommGroup (V S)] [∀ S, Module k (V S)]
  (Z : LinkedFieldTheory k V)

/-- The number of a closed linked bordism, by which it acts on the module of the empty surface. -/
noncomputable def value (W : LinkedBordism ExtendedSurface.empty ExtendedSurface.empty) : k :=
  Z.unit (Z.map W (Z.unit.symm 1))

/-- A closed linked bordism multiplies by its number. -/
theorem map_apply_of_closed (W : LinkedBordism ExtendedSurface.empty ExtendedSurface.empty)
    (v : V ExtendedSurface.empty) : Z.map W v = Z.value W • v := by
  have h : v = Z.unit v • Z.unit.symm 1 := by
    rw [← map_smul, smul_eq_mul, mul_one, LinearEquiv.symm_apply_apply]
  have h' : Z.map W (Z.unit.symm 1) = Z.value W • Z.unit.symm 1 := by
    rw [← map_smul, smul_eq_mul, mul_one, value, LinearEquiv.symm_apply_apply]
  rw [h, map_smul, h', smul_comm]

/-- **The number of a composite of closed linked bordisms is the product of the numbers.** -/
theorem value_comp (W W' : LinkedBordism ExtendedSurface.empty ExtendedSurface.empty) :
    Z.value (W.comp W') = Z.value W * Z.value W' := by
  rw [value, Z.map_comp, LinearMap.comp_apply, map_apply_of_closed, map_apply_of_closed, map_smul,
    map_smul, LinearEquiv.apply_symm_apply, smul_eq_mul, smul_eq_mul, mul_one, mul_comm]

/-- Equivalent closed linked bordisms have the same number. -/
theorem value_congr {W W' : LinkedBordism ExtendedSurface.empty ExtendedSurface.empty}
    (h : W.IsEquivalent W') : Z.value W = Z.value W' := by
  rw [value, value, Z.map_congr h]

/-- **Over a ring with two elements no theory has zero modules only**: the module of the empty
surface is the ring. -/
theorem isEmpty_punit [Nontrivial k] :
    IsEmpty (LinkedFieldTheory k fun _ : ExtendedSurface => PUnit) :=
  ⟨fun Z => one_ne_zero (α := k) (by
    rw [← Z.unit.apply_symm_apply 1, Subsingleton.elim (Z.unit.symm 1) 0, map_zero])⟩

/-- **The zero maps are no theory** over a ring with two elements: cylinders act as identities. -/
theorem not_forall_map_eq_zero [Nontrivial k] :
    ¬ ∀ (S S' : ExtendedSurface) (W : LinkedBordism S S'), Z.map W = 0 := fun h => by
  have h1 := LinearMap.congr_fun (Z.map_cylinder ExtendedSurface.empty) (Z.unit.symm 1)
  rw [h, LinearMap.zero_apply, LinearMap.id_apply] at h1
  have h2 := congrArg Z.unit h1
  rw [map_zero, LinearEquiv.apply_symm_apply] at h2
  exact zero_ne_one h2

end Ring

end Published2.LinkedFieldTheory
