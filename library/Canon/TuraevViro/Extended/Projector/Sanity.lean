import Canon.TuraevViro.Extended.Projector
import Canon.TuraevViro.Extended.DiscClosure.Sanity
import Canon.StringNet.Cylinder
import Canon.Lemmas.StringNet.ExtendedCylinderColour
import Canon.Lemmas.StringNet.ExtendedCylinderDualPair
import Canon.Lemmas.StringNet.ExtendedCylinderIdempotent
import Canon.Lemmas.StringNet.ExtendedCylinderLoops
import Canon.Lemmas.StringNet.ExtendedCylinderSphere
import Canon.Lemmas.StringNet.ExtendedCylinderUnit

/-!
# Tests for the cylinder operator and the maps of colours of a triangulated extended surface

* In characteristic zero the operator is natural in the colours, is idempotent for discs of
  any colours and does not depend on the dual pairs of morphisms between the colours of the
  strands; other square roots of the dimensions give operators conjugate by signs.  Without
  discs it is `StringNet.cylinderStateSum`, and discs coloured by the unit object of the centre
  may be removed.  A bijection onto the string nets of the surface without the vertices carries
  it to the product of the loop operators of all vertices.  On the sphere with one vertex it is
  the normalised sum of the crossing scalars; for graded vector spaces and one disc with the
  half-braiding of a character (a single tube) it is the identity or zero as the character is
  trivial or not; a disc coloured over a direct sum gives a proper projector.
* Outside the domain of the source, where the sum of the squared dimensions is zero, it is zero.
* Morphisms of colours act functorially and linearly in every disc: on a decomposable vector
  they change the vectors of the discs alone, isomorphisms give isomorphisms, a direct sum at a
  disc splits the space, and a scalar at one disc acts by that scalar: on the
  triangle closed by a disc coloured by the unit object, twice the identity is not the
  identity.
-/

namespace TuraevViro.ProjectorSanity

open CategoryTheory MonoidalCategory TensorCat PivotalCategoryB CombinatorialMapB StringNet
open Autonomous TensorNetwork StateSum
open scoped TensorProduct

universe w v u t

section Operator

variable (k : Type w) [Field k] [IsAlgClosed k] [CharZero k] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  {D V E F : Type t} [Finite D] (M : CombinatorialMapB D V E F) (o : StringNet.Orientation M)
  (base : {b : F → D // ∀ f, M.face (b f) = f})
  (r : {r : SimpleClass C → k // ∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = dim i.out})

/-- The operator is a projector for discs coloured by any objects of the centre, so with any
half-braidings at the crossings of the tubes. -/
theorem cylinderOperator_comp_self (Y : F → Option (Center C)) :
    cylinderOperator k M o base Y r ∘ₗ cylinderOperator k M o base Y r =
      cylinderOperator k M o base Y r :=
  StringNet.cylinderOperator_comp_self k M o base Y r

/-- The operator does not depend on dual pairs: on the summand of a labelling it is the state
sum of the cylinder written with any dual pairs `b X X'`, `b' X X'` of families of morphisms
`X ⟶ X'` and `X' ⟶ X` for the trace pairings. -/
theorem cylinderOperator_comp_discLabelIncl_eq_sum (Y : F → Option (Center C))
    {ι : C → C → Type*} [∀ X X', Fintype (ι X X')] (b : ∀ X X' : C, ι X X' → (X ⟶ X'))
    (b' : ∀ X X' : C, ι X X' → (X' ⟶ X))
    (hb : ∀ X X', IsDualPair (tracePairing (scalarTraceForm k) X X') (b X X') (b' X X'))
    (l : E → SimpleClass C) :
    cylinderOperator k M o base Y r ∘ₗ discLabelIncl k M o base Y l =
      (∑ᶠ i : SimpleClass C, scalarDim k i.out ^ 2)⁻¹ ^ Nat.card V •
        ∑ᶠ l' : E → SimpleClass C, ∑ᶠ κ : V → SimpleClass C,
          ((∏ᶠ v, scalarDim k (κ v).out) * ∏ᶠ e, r.1 (l e) * r.1 (l' e)) •
            (discLabelIncl k M o base Y l' ∘ₗ
              (∑ᶠ s : ∀ e, ι (loopColour o (fun v => (κ v).out) (fun e => (l e).out) e)
                  (l' e).out,
                PiTensorProduct.map fun f => Linear.rightComp k (𝟙_ C)
                  (discMap (Y f) (listMap (fun d => signedMap (o.1 d) (b _ _ (s (M.edge d)))
                    (b' _ _ (s (M.edge d)))) (walk M (base.1 f))))) ∘ₗ
              discLoopsTensor k M o base.1 Y (fun v => (κ v).out) fun e => (l e).out) := by
  exact StringNet.cylinderOperator_comp_discLabelIncl_eq_sum k M o base Y r b b' hb l

/-- Isomorphic colours have conjugate operators. -/
theorem exists_comp_cylinderOperator_of_iso (Y Y' : F → Option (Center C))
    (hY : ∀ f, (Y f = none ∧ Y' f = none) ∨
      ∃ y y' : Center C, Y f = some y ∧ Y' f = some y' ∧ Nonempty (y ≅ y')) :
    ∃ Φ : extendedStateSpace k C M o base Y ≃ₗ[k] extendedStateSpace k C M o base Y',
      Φ.toLinearMap ∘ₗ cylinderOperator k M o base Y r =
        cylinderOperator k M o base Y' r ∘ₗ Φ.toLinearMap :=
  exists_linearEquiv_comp_cylinderOperator_of_nonempty_iso k M o base Y Y' hY r

/-- Without discs the operator is the state sum of the cylinder over the surface, for square
roots that agree on dual classes. -/
theorem cylinderOperator_none (hdual : ∀ i, r.1 (SimpleClass.dual k i) = r.1 i) :
    (cylinderOperator k M o base (fun _ => none) r :
      stateSpace k C M o base →ₗ[k] stateSpace k C M o base) =
        cylinderStateSum k M o base ⟨r.1, r.2, hdual⟩ :=
  rfl

/-- Discs coloured by the unit object of the centre may be removed: an isomorphism onto the
state space of the surface without discs carries the operator to the state sum of the
cylinder. -/
theorem exists_linearEquiv_comp_cylinderOperator (Y : F → Option (Center C))
    (hY : ∀ f, Y f = none ∨ Y f = some (𝟙_ (Center C)))
    (hdual : ∀ i, r.1 (SimpleClass.dual k i) = r.1 i) :
    ∃ Φ : extendedStateSpace k C M o base Y ≃ₗ[k] stateSpace k C M o base,
      Φ.toLinearMap ∘ₗ cylinderOperator k M o base Y r =
        cylinderStateSum k M o base ⟨r.1, r.2, hdual⟩ ∘ₗ Φ.toLinearMap :=
  exists_linearEquiv_comp_cylinderOperator_unit k M o base Y hY r

/-- The prisms and tubes add loops: a bijection onto the string nets of the surface without the
vertices, with boundary values `Z`, carries the operator of the discs coloured by the duals to
the product of the loop operators of all vertices. -/
theorem exists_bijective_comp_cylinderOperator [Fintype V] [DecidableEq V]
    (Z : F → Option (DrinfeldCenter C)) :
    ∃ π : extendedStateSpace k C M o base (fun f => (Z f).map fun X => (Xᘁ : DrinfeldCenter C))
        →ₗ[k] extendedSpace k C M o base.1 Z,
      Function.Bijective π ∧
        π ∘ₗ cylinderOperator k M o base
            (fun f => (Z f).map fun X => (Xᘁ : DrinfeldCenter C)) r =
          Finset.univ.noncommProd (extendedPlaquette k (C := C) M o base.1 Z)
              (fun p _ q _ _ => commute_extendedPlaquette k M o base.1 Z p q) ∘ₗ π :=
  ⟨extendedWeightedDualGraphMap k M o base Z r.1,
    bijective_extendedWeightedDualGraphMap k M o base Z r.1
      fun i => ne_zero_of_sq_smul_id_eq_dim k (r.2 i),
    extendedWeightedDualGraphMap_comp_cylinderOperator_eq_noncommProd k M o base Z r⟩

/-- The square roots are a harmless choice: two choices give operators that are conjugate by an
automorphism that multiplies the summand of every labelling by a sign. -/
theorem exists_comp_cylinderOperator_eq_cylinderOperator_comp (Y : F → Option (Center C))
    (r' : {r : SimpleClass C → k // ∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = dim i.out}) :
    ∃ S : extendedStateSpace k C M o base Y ≃ₗ[k] extendedStateSpace k C M o base Y,
      (∀ (l : E → SimpleClass C)
        (y : ⨂[k] f : F, (𝟙_ C ⟶
          discWord (Y f) (boundaryWord M o base.1 (fun e => (l e).out) f))),
        S (discLabelIncl k M o base Y l y) = discLabelIncl k M o base Y l y ∨
          S (discLabelIncl k M o base Y l y) = -discLabelIncl k M o base Y l y) ∧
      S.toLinearMap ∘ₗ cylinderOperator k M o base Y r =
        cylinderOperator k M o base Y r' ∘ₗ S.toLinearMap :=
  exists_linearEquiv_comp_cylinderOperator_roots k M o base Y r r'

/-- The operator is natural in the colours, over any objects of `C`: the morphisms of the centre
composed at the legs of the discs intertwine the two operators. -/
theorem exists_linearMap_comp_cylinderOperator_of_hom (y y' : F → Center C)
    (h : ∀ f, y f ⟶ y' f) :
    ∃ Φ : extendedStateSpace k C M o base (fun f => some (y f)) →ₗ[k]
        extendedStateSpace k C M o base (fun f => some (y' f)),
      Φ ∘ₗ cylinderOperator k M o base (fun f => some (y f)) r =
          cylinderOperator k M o base (fun f => some (y' f)) r ∘ₗ Φ ∧
        ∀ l : E → SimpleClass C,
          Φ ∘ₗ discLabelIncl k M o base (fun f => some (y f)) l =
            discLabelIncl k M o base (fun f => some (y' f)) l ∘ₗ
              PiTensorProduct.map fun f => Linear.rightComp k (𝟙_ C)
                ((h f).f ▷ boundaryWord M o base.1 (fun e => (l e).out) f) :=
  ⟨extendedStateSpaceMap k M o base (Y := fun f => some (y f)) (Y' := fun f => some (y' f)) h,
    extendedStateSpaceMap_comp_cylinderOperator k M o base _ r,
    extendedStateSpaceMap_comp_discLabelIncl k M o base (Y := fun f => some (y f))
      (Y' := fun f => some (y' f)) h⟩

/-- On the sphere with one vertex and no disc the operator is the identity. -/
theorem cylinderOperator_loopSphere_none
    (hD : ∑ᶠ i : SimpleClass C, scalarDim k i.out ^ 2 ≠ 0) :
    cylinderOperator k loopSphere loopSphereOrientation ⟨id, by decide⟩
      (fun _ => (none : Option (Center C))) r = LinearMap.id := by
  rw [cylinderOperator_loopSphere_of_crossScalar k (fun _ => none) (fun _ _ => 1)
      (fun _ => Or.inl ⟨rfl, fun _ => rfl⟩) r]
  simp only [one_mul, inv_mul_cancel₀ hD, one_smul]

/-- On the sphere with one vertex and discs of unit objects with half-braidings, the operator is
the mean of the crossing scalars weighted by the squares of the dimensions. -/
theorem cylinderOperator_loopSphere (Y : Fin 2 → Option (Center C))
    (c : Fin 2 → SimpleClass C → k)
    (hY : ∀ f, (Y f = none ∧ ∀ i, c f i = 1) ∨
      ∃ β : HalfBraiding (𝟙_ C), Y f = some ⟨𝟙_ C, β⟩ ∧ ∀ i : SimpleClass C,
        (β.β ((i.out)ᘁ)).inv = c f i • ((ρ_ ((i.out)ᘁ)).hom ≫ (λ_ ((i.out)ᘁ)).inv)) :
    cylinderOperator k loopSphere loopSphereOrientation ⟨id, by decide⟩ Y r =
      ((∑ᶠ i : SimpleClass C, scalarDim k i.out ^ 2)⁻¹ *
        ∑ᶠ i : SimpleClass C, c 0 i * c 1 i * scalarDim k i.out ^ 2) • LinearMap.id :=
  cylinderOperator_loopSphere_of_crossScalar k Y c hY r

end Operator

section Characters

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {G : Type v} [Group G] [Finite G]
  (ω : groupCohomology.mulCocycles₃ G kˣ)

/-- A single tube: on the sphere with one disc, whose colour is the unit object with the
half-braiding of a character `χ`, the operator is the identity if `χ` is trivial and zero
otherwise. -/
theorem cylinderOperator_oneTube (χ : G →* kˣ) (β : HalfBraiding (𝟙_ (VecG k ω)))
    (hβ : ∀ g : G, (β.β (VecG.single k ω g)).hom = ((χ g : kˣ) : k) •
      ((λ_ (VecG.single k ω g)).hom ≫ (ρ_ (VecG.single k ω g)).inv))
    (r : {r : SimpleClass (VecG k ω) → k // ∀ i, r i ^ 2 • 𝟙 (𝟙_ (VecG k ω)) = dim i.out}) :
    (χ = 1 → cylinderOperator k loopSphere loopSphereOrientation ⟨id, by decide⟩
      ![some ⟨𝟙_ (VecG k ω), β⟩, none] r = LinearMap.id) ∧
    (χ ≠ 1 → cylinderOperator k loopSphere loopSphereOrientation ⟨id, by decide⟩
      ![some ⟨𝟙_ (VecG k ω), β⟩, none] r = 0) :=
  cylinderOperator_loopSphere_vecG_disc_eq ω χ β hβ r

/-- A non-trivial character gives a tube whose operator is not the identity: the half-braiding
matters. -/
theorem exists_oneTube_ne_id (χ : G →* kˣ) (hχ : χ ≠ 1)
    (r : {r : SimpleClass (VecG k ω) → k // ∀ i, r i ^ 2 • 𝟙 (𝟙_ (VecG k ω)) = dim i.out}) :
    ∃ β : HalfBraiding (𝟙_ (VecG k ω)),
      (∀ g : G, (β.β (VecG.single k ω g)).hom = ((χ g : kˣ) : k) •
        ((λ_ (VecG.single k ω g)).hom ≫ (ρ_ (VecG.single k ω g)).inv)) ∧
      cylinderOperator k loopSphere loopSphereOrientation ⟨id, by decide⟩
        ![some ⟨𝟙_ (VecG k ω), β⟩, none] r ≠ LinearMap.id :=
  exists_halfBraiding_cylinderOperator_loopSphere_ne_id ω χ hχ r

/-- Two tubes: with two characters the operator is the identity or zero as their product is
trivial or not. -/
theorem cylinderOperator_twoTubes (χ₀ χ₁ : G →* kˣ) (β₀ β₁ : HalfBraiding (𝟙_ (VecG k ω)))
    (hβ₀ : ∀ g : G, (β₀.β (VecG.single k ω g)).hom = ((χ₀ g : kˣ) : k) •
      ((λ_ (VecG.single k ω g)).hom ≫ (ρ_ (VecG.single k ω g)).inv))
    (hβ₁ : ∀ g : G, (β₁.β (VecG.single k ω g)).hom = ((χ₁ g : kˣ) : k) •
      ((λ_ (VecG.single k ω g)).hom ≫ (ρ_ (VecG.single k ω g)).inv))
    (r : {r : SimpleClass (VecG k ω) → k // ∀ i, r i ^ 2 • 𝟙 (𝟙_ (VecG k ω)) = dim i.out}) :
    (χ₀ * χ₁ = 1 → cylinderOperator k loopSphere loopSphereOrientation ⟨id, by decide⟩
      ![some ⟨𝟙_ (VecG k ω), β₀⟩, some ⟨𝟙_ (VecG k ω), β₁⟩] r = LinearMap.id) ∧
    (χ₀ * χ₁ ≠ 1 → cylinderOperator k loopSphere loopSphereOrientation ⟨id, by decide⟩
      ![some ⟨𝟙_ (VecG k ω), β₀⟩, some ⟨𝟙_ (VecG k ω), β₁⟩] r = 0) :=
  cylinderOperator_loopSphere_vecG_two_discs_eq ω χ₀ χ₁ β₀ β₁ hβ₀ hβ₁ r

/-- A disc coloured by the tensor product of two characters, an object over `𝟙 ⊗ 𝟙` whose
half-braiding crosses with both factors in turn, acts as the two tubes do. -/
theorem cylinderOperator_oneTube_tensor (χ₀ χ₁ : G →* kˣ) (β₀ β₁ : HalfBraiding (𝟙_ (VecG k ω)))
    (hβ₀ : ∀ g : G, (β₀.β (VecG.single k ω g)).hom = ((χ₀ g : kˣ) : k) •
      ((λ_ (VecG.single k ω g)).hom ≫ (ρ_ (VecG.single k ω g)).inv))
    (hβ₁ : ∀ g : G, (β₁.β (VecG.single k ω g)).hom = ((χ₁ g : kˣ) : k) •
      ((λ_ (VecG.single k ω g)).hom ≫ (ρ_ (VecG.single k ω g)).inv))
    (r : {r : SimpleClass (VecG k ω) → k // ∀ i, r i ^ 2 • 𝟙 (𝟙_ (VecG k ω)) = dim i.out}) :
    (χ₀ * χ₁ = 1 → cylinderOperator k loopSphere loopSphereOrientation ⟨id, by decide⟩
      ![some (⟨𝟙_ (VecG k ω), β₀⟩ ⊗ ⟨𝟙_ (VecG k ω), β₁⟩), none] r = LinearMap.id) ∧
    (χ₀ * χ₁ ≠ 1 → cylinderOperator k loopSphere loopSphereOrientation ⟨id, by decide⟩
      ![some (⟨𝟙_ (VecG k ω), β₀⟩ ⊗ ⟨𝟙_ (VecG k ω), β₁⟩), none] r = 0) :=
  cylinderOperator_loopSphere_vecG_disc_tensor_eq ω χ₀ χ₁ β₀ β₁ hβ₀ hβ₁ r

/-- A disc coloured by any object of the centre with a character `χ` as a retract: the operator
is not zero for the trivial character and not the identity for another one. -/
theorem cylinderOperator_oneTube_of_retract (χ : G →* kˣ) (β : HalfBraiding (𝟙_ (VecG k ω)))
    (hβ : ∀ g : G, (β.β (VecG.single k ω g)).hom = ((χ g : kˣ) : k) •
      ((λ_ (VecG.single k ω g)).hom ≫ (ρ_ (VecG.single k ω g)).inv))
    (y : Center (VecG k ω)) (ψ : Quiver.Hom (V := Center (VecG k ω)) ⟨𝟙_ (VecG k ω), β⟩ y)
    (π : y ⟶ ⟨𝟙_ (VecG k ω), β⟩) (h : ψ ≫ π = 𝟙 _)
    (r : {r : SimpleClass (VecG k ω) → k // ∀ i, r i ^ 2 • 𝟙 (𝟙_ (VecG k ω)) = dim i.out}) :
    (χ = 1 → cylinderOperator k loopSphere loopSphereOrientation ⟨id, by decide⟩
      ![some y, none] r ≠ 0) ∧
    (χ ≠ 1 → cylinderOperator k loopSphere loopSphereOrientation ⟨id, by decide⟩
      ![some y, none] r ≠ LinearMap.id) :=
  have hr := range_cylinderOperator_loopSphere_vecG_disc_ne_of_retract ω χ β hβ y ψ π h r
  ⟨fun hχ h0 => hr.1 hχ ((congrArg LinearMap.range h0).trans LinearMap.range_zero),
    fun hχ h1 => hr.2 hχ ((congrArg LinearMap.range h1).trans LinearMap.range_id)⟩

/-- A disc coloured over a direct sum of two unit objects can give a projector that is neither
zero nor the identity: its range is a line. -/
theorem exists_oneTube_proper_projector (χ : G →* kˣ) (hχ : χ ≠ 1)
    (r : {r : SimpleClass (VecG k ω) → k // ∀ i, r i ^ 2 • 𝟙 (𝟙_ (VecG k ω)) = dim i.out}) :
    ∃ (c : Limits.BinaryBicone (𝟙_ (VecG k ω)) (𝟙_ (VecG k ω))) (y : Center (VecG k ω)),
      Nonempty c.IsBilimit ∧ y.1 = c.pt ∧
      cylinderOperator k loopSphere loopSphereOrientation ⟨id, by decide⟩ ![some y, none] r ≠ 0 ∧
      cylinderOperator k loopSphere loopSphereOrientation ⟨id, by decide⟩ ![some y, none] r ≠
        LinearMap.id ∧
      Module.finrank k (LinearMap.range (cylinderOperator k loopSphere loopSphereOrientation
        ⟨id, by decide⟩ ![some y, none] r)) = 1 := by
  obtain ⟨c, y, hc, hy, -, h0, h1, hr⟩ :=
    StringNet.exists_cylinderOperator_loopSphere_vecG_disc_comp_self ω χ hχ r
  exact ⟨c, y, hc, hy,
    fun h => h0 ((congrArg LinearMap.range h).trans LinearMap.range_zero),
    fun h => h1 ((congrArg LinearMap.range h).trans LinearMap.range_id), hr⟩

end Characters

section ZeroDimension

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  {D V E F : Type t} [Finite D] (M : CombinatorialMapB D V E F) (o : StringNet.Orientation M)
  (base : {b : F → D // ∀ f, M.face (b f) = f}) (Y : F → Option (Center C))
  (r : {r : SimpleClass C → k // ∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = dim i.out})

/-- Outside the domain of the source: if the sum of the squared dimensions is zero and the
surface has a vertex, the operator is zero. -/
theorem cylinderOperator_eq_zero [Nonempty V]
    (h : ∑ᶠ i : SimpleClass C, scalarDim k i.out ^ 2 = 0) :
    cylinderOperator k M o base Y r = 0 := by
  have : Finite V := Finite.of_surjective M.vert M.vert_surjective
  unfold cylinderOperator
  rw [h, inv_zero, zero_pow Nat.card_pos.ne']
  exact zero_smul k _

end ZeroDimension

section Colours

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [RigidCategory C] [PivotalCategoryB C]
  {n : ℕ} {ι : Type} {K : PreAbstractSimplicialComplex (Fin n)} {P : Set (Fin 3 → Fin n)}
  {v : ι → Fin n} (S : DiscClosure K P v) {Y Y' Y'' : ι → Center C}

/-- Morphisms of colours, as morphisms on all 2-cells of the closed surface. -/
abbrev discHom (g : ∀ j, Y j ⟶ Y' j) :
    ∀ f, DiscHom (S.colours Y f) (S.colours Y' f)
  | .inl _ => PUnit.unit
  | .inr j => g j

/-- The map of colours is that of an extended surface for these morphisms. -/
theorem colourMap_eq (g : ∀ j, Y j ⟶ Y' j) :
    S.colourMap k g = extendedStateSpaceMap k S.toMap S.orientation S.base (discHom S g) := by
  unfold DiscClosure.colourMap extendedStateSpaceMap
  congr 1

/-- Composition at the discs is composition of the maps of colours. -/
theorem colourMap_comp (g : ∀ j, Y j ⟶ Y' j) (h : ∀ j, Y' j ⟶ Y'' j) :
    S.colourMap k h ∘ₗ S.colourMap k g = S.colourMap k fun j => g j ≫ h j := by
  classical
  rw [colourMap_eq, colourMap_eq, colourMap_eq]
  refine discLabelIncl_hom_ext k S.toMap S.orientation S.base _ fun l y => ?_
  rw [LinearMap.comp_apply, extendedStateSpaceMap_discLabelIncl,
    extendedStateSpaceMap_discLabelIncl, extendedStateSpaceMap_discLabelIncl]
  congr 1
  unfold discWordMapTensor
  rw [← LinearMap.comp_apply, ← PiTensorProduct.map_comp]
  congr 2
  funext f
  ext ψ
  cases f with
  | inl t => exact (Category.assoc ψ _ _).trans (congrArg (ψ ≫ ·) (Category.id_comp _))
  | inr j =>
    exact (Category.assoc ψ _ _).trans (congrArg (ψ ≫ ·) (comp_whiskerRight _ _ _).symm)

/-- Identities of the colours act by the identity. -/
theorem colourMap_id : S.colourMap k (fun j => 𝟙 (Y j)) = LinearMap.id := by
  classical
  rw [colourMap_eq]
  refine discLabelIncl_hom_ext k S.toMap S.orientation S.base _ fun l y => ?_
  rw [extendedStateSpaceMap_discLabelIncl, LinearMap.id_apply]
  congr 1
  unfold discWordMapTensor
  refine (LinearMap.congr_fun ((congrArg PiTensorProduct.map (funext fun f => ?_)).trans
    PiTensorProduct.map_id) y).trans rfl
  ext ψ
  cases f with
  | inl t => exact Category.comp_id ψ
  | inr j => exact (congrArg (ψ ≫ ·) (id_whiskerRight _ _)).trans (Category.comp_id ψ)

/-- A zero morphism at a disc acts by zero. -/
theorem colourMap_eq_zero [MonoidalPreadditive C] (g : ∀ j, Y j ⟶ Y' j) (j₀ : ι) (hj : (g j₀).f = 0) :
    S.colourMap k g = 0 := by
  classical
  rw [colourMap_eq]
  refine discLabelIncl_hom_ext k S.toMap S.orientation S.base _ fun l y => ?_
  rw [extendedStateSpaceMap_discLabelIncl]
  have h0 : discWordMapTensor k S.toMap S.orientation S.base.1 (discHom S g)
      (fun e => (l e).out) = 0 := by
    refine PiTensorProduct.ext (MultilinearMap.ext fun ψ => ?_)
    simp only [discWordMapTensor, LinearMap.compMultilinearMap_apply, PiTensorProduct.map_tprod]
    refine ((PiTensorProduct.tprod k).map_coord_zero (Sum.inr j₀) ?_).trans rfl
    show ψ (Sum.inr j₀) ≫ (g j₀).f ▷ _ = 0
    exact (congrArg (ψ (Sum.inr j₀) ≫ ·) ((congrArg (· ▷ _) hj).trans MonoidalPreadditive.zero_whiskerRight)).trans Limits.comp_zero
  rw [h0]
  simp

/-- A scalar at one disc and identities at the others act by the scalar. -/
theorem colourMap_smul_id [MonoidalPreadditive C] [MonoidalLinear k C] [DecidableEq ι]
    (g : ∀ j, Y j ⟶ Y j) (c : k) (j₀ : ι)
    (hg : ∀ j, (g j).f = (if j = j₀ then c else 1) • 𝟙 (Y j).1) :
    S.colourMap k g = c • LinearMap.id := by
  classical
  rw [colourMap_eq]
  refine discLabelIncl_hom_ext k S.toMap S.orientation S.base _ fun l y => ?_
  rw [extendedStateSpaceMap_discLabelIncl, LinearMap.smul_apply, LinearMap.id_apply,
    ← map_smul]
  congr 1
  have h : (fun f => Linear.rightComp k (𝟙_ C) (discWordMap (discHom S g f)
      (boundaryWord S.toMap S.orientation S.base.1 (fun e => (l e).out) f))) =
      Function.update (fun _ => LinearMap.id) (Sum.inr j₀) (c • LinearMap.id) := by
    funext f
    ext ψ
    cases f with
    | inl t =>
      rw [Function.update_of_ne (by simp)]
      exact Category.comp_id ψ
    | inr j =>
      refine ((congrArg (ψ ≫ ·) (show (g j).f ▷ _ = (if j = j₀ then c else 1) • 𝟙 _ by
        rw [hg, MonoidalLinear.smul_whiskerRight, id_whiskerRight])).trans
          (Linear.comp_smul _ _ _ _ _ _)).trans ?_
      by_cases hj : j = j₀
      · subst hj
        rw [if_pos rfl, Function.update_self]
        exact congrArg (c • ·) (Category.comp_id ψ)
      · rw [if_neg hj, Function.update_of_ne (by simp [hj]), one_smul]
        exact Category.comp_id ψ
  unfold discWordMapTensor
  rw [h, PiTensorProduct.map_update_smul, Function.update_eq_self, PiTensorProduct.map_id,
    LinearMap.smul_apply, LinearMap.id_apply]

/-- The value on a decomposable vector: the vectors of the triangles stay, and the vector of the
disc `j` is composed with `g j` at the factor of its colour. -/
theorem colourMap_include_tprod (g : ∀ j, Y j ⟶ Y' j) (l : K.OrdEdge → SimpleClass C)
    (φ : ∀ f, 𝟙_ C ⟶ discWord (S.colours Y f)
      (boundaryWord S.toMap S.orientation S.base.1 (fun e => (l e).out) f))
    (φ' : ∀ f, 𝟙_ C ⟶ discWord (S.colours Y' f)
      (boundaryWord S.toMap S.orientation S.base.1 (fun e => (l e).out) f))
    (ht : ∀ t, φ' (Sum.inl t) = φ (Sum.inl t))
    (hd : ∀ j, φ' (Sum.inr j) = φ (Sum.inr j) ≫
      (g j).f ▷ boundaryWord S.toMap S.orientation S.base.1 (fun e => (l e).out) (Sum.inr j)) :
    S.colourMap k g (S.include_ k Y l (PiTensorProduct.tprod k φ)) =
      S.include_ k Y' l (PiTensorProduct.tprod k φ') := by
  classical
  rw [colourMap_eq]
  refine (extendedStateSpaceMap_discLabelIncl k S.toMap S.orientation S.base (discHom S g) l
    (PiTensorProduct.tprod k φ)).trans (congrArg _ ?_)
  unfold discWordMapTensor
  refine (PiTensorProduct.map_tprod _ _).trans (congrArg _ (funext fun f => ?_))
  cases f with
  | inl t => exact (Category.comp_id (φ (Sum.inl t))).trans (ht t).symm
  | inr j => exact (hd j).symm

/-- Isomorphic colours give isomorphic state spaces, by mutually inverse maps of colours. -/
theorem colourMap_iso (i : ∀ j, Y j ≅ Y' j) :
    ∃ Φ : S.space k Y ≃ₗ[k] S.space k Y',
      Φ.toLinearMap = S.colourMap k (fun j => (i j).hom) ∧
        Φ.symm.toLinearMap = S.colourMap k (fun j => (i j).inv) := by
  refine ⟨LinearEquiv.ofLinearMap (S.colourMap k fun j => (i j).hom)
    (S.colourMap k fun j => (i j).inv) ?_ ?_, rfl, rfl⟩
  · rw [colourMap_comp]
    simp only [Iso.inv_hom_id]
    exact colourMap_id k S
  · rw [colourMap_comp]
    simp only [Iso.hom_inv_id]
    exact colourMap_id k S

/-- A direct sum at one disc splits the state space: if two projections followed by their
inclusions have sum the identity at the disc `j₀` and are each the identity at the other
discs, the two composites on the state spaces have sum the identity. -/
theorem colourMap_comp_add_comp [MonoidalPreadditive C] [DecidableEq ι]
    {Y₀ Y₁ : ι → Center C} (ψ₀ : ∀ j, Y₀ j ⟶ Y j) (π₀ : ∀ j, Y j ⟶ Y₀ j)
    (ψ₁ : ∀ j, Y₁ j ⟶ Y j) (π₁ : ∀ j, Y j ⟶ Y₁ j) (j₀ : ι)
    (hsum : (π₀ j₀).f ≫ (ψ₀ j₀).f + (π₁ j₀).f ≫ (ψ₁ j₀).f = 𝟙 (Y j₀).1)
    (h₀ : ∀ j, j ≠ j₀ → (π₀ j).f ≫ (ψ₀ j).f = 𝟙 (Y j).1)
    (h₁ : ∀ j, j ≠ j₀ → (π₁ j).f ≫ (ψ₁ j).f = 𝟙 (Y j).1) :
    S.colourMap k ψ₀ ∘ₗ S.colourMap k π₀ + S.colourMap k ψ₁ ∘ₗ S.colourMap k π₁ =
      LinearMap.id := by
  classical
  rw [colourMap_eq, colourMap_eq, colourMap_eq, colourMap_eq]
  refine extendedStateSpaceMap_comp_add_comp k S.toMap S.orientation S.base (discHom S ψ₀)
    (discHom S π₀) (discHom S ψ₁) (discHom S π₁) (Sum.inr j₀) (fun W => ?_) (fun f hf W => ?_)
    (fun f hf W => ?_)
  · show (π₀ j₀).f ▷ W ≫ (ψ₀ j₀).f ▷ W + (π₁ j₀).f ▷ W ≫ (ψ₁ j₀).f ▷ W = 𝟙 ((Y j₀).1 ⊗ W)
    rw [← comp_whiskerRight, ← comp_whiskerRight, ← MonoidalPreadditive.add_whiskerRight, hsum,
      id_whiskerRight]
  · cases f with
    | inl t => exact Category.comp_id (𝟙 W)
    | inr j =>
      show (π₀ j).f ▷ W ≫ (ψ₀ j).f ▷ W = 𝟙 ((Y j).1 ⊗ W)
      rw [← comp_whiskerRight, h₀ j fun h => hf (congrArg Sum.inr h), id_whiskerRight]
  · cases f with
    | inl t => exact Category.comp_id (𝟙 W)
    | inr j =>
      show (π₁ j).f ▷ W ≫ (ψ₁ j).f ▷ W = 𝟙 ((Y j).1 ⊗ W)
      rw [← comp_whiskerRight, h₁ j fun h => hf (congrArg Sum.inr h), id_whiskerRight]

/-- Morphisms of colours act linearly in every disc: sums at one disc give the sum of the maps. -/
theorem colourMap_add [MonoidalPreadditive C] [DecidableEq ι] (g g' s : ∀ j, Y j ⟶ Y' j) (j₀ : ι)
    (hs : (s j₀).f = (g j₀).f + (g' j₀).f) (hg : ∀ j, j ≠ j₀ → g j = s j)
    (hg' : ∀ j, j ≠ j₀ → g' j = s j) :
    S.colourMap k s = S.colourMap k g + S.colourMap k g' := by
  classical
  rw [colourMap_eq, colourMap_eq, colourMap_eq]
  refine discLabelIncl_hom_ext k S.toMap S.orientation S.base _ fun l y => ?_
  rw [LinearMap.add_apply, extendedStateSpaceMap_discLabelIncl,
    extendedStateSpaceMap_discLabelIncl, extendedStateSpaceMap_discLabelIncl, ← map_add]
  congr 1
  let m (h : ∀ j, Y j ⟶ Y' j) := fun f => Linear.rightComp k (𝟙_ C) (discWordMap (discHom S h f)
    (boundaryWord S.toMap S.orientation S.base.1 (fun e => (l e).out) f))
  show PiTensorProduct.map (m s) y = PiTensorProduct.map (m g) y + PiTensorProduct.map (m g') y
  have hu : ∀ h, (∀ j, j ≠ j₀ → h j = s j) →
      m h = Function.update (m s) (Sum.inr j₀) (m h (Sum.inr j₀)) := fun h hh => by
    funext f
    by_cases hf : f = Sum.inr j₀
    · subst hf
      rw [Function.update_self]
    · rw [Function.update_of_ne hf]
      cases f with
      | inl t => rfl
      | inr j => simp only [m]; congr 2; exact hh j fun h => hf (congrArg Sum.inr h)
  rw [hu g hg, hu g' hg', ← LinearMap.add_apply, ← PiTensorProduct.map_update_add]
  congr 2
  refine (Function.update_eq_self (Sum.inr j₀) (m s)).symm.trans (congrArg _ ?_)
  ext ψ
  show ψ ≫ (s j₀).f ▷ _ = ψ ≫ (g j₀).f ▷ _ + ψ ≫ (g' j₀).f ▷ _
  rw [hs]
  exact (congrArg (ψ ≫ ·) (MonoidalPreadditive.add_whiskerRight _ _)).trans (Preadditive.comp_add ..)

/-- Scalars at the discs act by their product: every disc enters once. -/
theorem colourMap_smul_all [MonoidalPreadditive C] [MonoidalLinear k C] [Fintype ι]
    (g s : ∀ j, Y j ⟶ Y' j) (c : ι → k) (hs : ∀ j, (s j).f = c j • (g j).f) :
    S.colourMap k s = (∏ j, c j) • S.colourMap k g := by
  classical
  rw [colourMap_eq, colourMap_eq]
  refine discLabelIncl_hom_ext k S.toMap S.orientation S.base _ fun l y => ?_
  rw [LinearMap.smul_apply, extendedStateSpaceMap_discLabelIncl,
    extendedStateSpaceMap_discLabelIncl, ← map_smul]
  congr 1
  unfold discWordMapTensor
  rw [← LinearMap.smul_apply]
  refine LinearMap.congr_fun (PiTensorProduct.ext (MultilinearMap.ext fun φ => ?_)) y
  simp only [LinearMap.compMultilinearMap_apply, PiTensorProduct.map_tprod, LinearMap.smul_apply]
  have : Fintype K.OrdTriangle := @Fintype.ofFinite _ (Subtype.finite)
  rw [show ∏ j, c j = ∏ f, Sum.elim (fun _ : K.OrdTriangle => (1 : k)) c f by
    rw [Fintype.prod_sum_type]; simp]
  refine Eq.trans (congrArg _ (funext fun f => ?_))
    ((PiTensorProduct.tprod k).map_smul_univ _ _)
  cases f with
  | inl t => exact (one_smul k _).symm
  | inr j =>
    show φ (Sum.inr j) ≫ (s j).f ▷ _ = c j • (φ (Sum.inr j) ≫ (g j).f ▷ _)
    rw [hs]
    exact (congrArg (φ (Sum.inr j) ≫ ·) (MonoidalLinear.smul_whiskerRight ..)).trans
      (Linear.comp_smul ..)

/-- The maps of colours commute with the operators of the cylinders. -/
theorem colourMap_comp_projector [CharZero k] [IsAlgClosed k] [MonoidalPreadditive C]
    [MonoidalLinear k C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C] (g : ∀ j, Y j ⟶ Y' j)
    (r : {r : SimpleClass C → k // ∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = dim i.out}) :
    S.colourMap k g ∘ₗ S.projector k Y r = S.projector k Y' r ∘ₗ S.colourMap k g := by
  rw [colourMap_eq]
  exact extendedStateSpaceMap_comp_cylinderOperator k S.toMap S.orientation S.base
    (discHom S g) r

end Colours

section ClosedTriangle

open DiscClosureSanity

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsFusion k C]

/-- On the triangle closed by one disc coloured by the unit object of the centre, a morphism
`c • 𝟙` at the disc acts by `c`; as the space is not zero, it is not the identity for `c ≠ 1`. -/
theorem colourMap_closedTriangle (g : ∀ _ : Fin 1, 𝟙_ (Center C) ⟶ 𝟙_ (Center C)) (c : k)
    (hg : (g 0).f = c • 𝟙 (𝟙_ C)) :
    closedTriangle.colourMap k g = c • LinearMap.id ∧
      (c ≠ 1 → closedTriangle.colourMap k g ≠ LinearMap.id) := by
  have h : closedTriangle.colourMap k g = c • LinearMap.id :=
    colourMap_smul_id k closedTriangle g c 0 fun j => by
      rw [Fin.fin_one_eq_zero j, if_pos rfl]
      exact hg
  refine ⟨h, fun hc he => ?_⟩
  have hb : closedTriangle.colours (fun _ => 𝟙_ (Center C)) = fun f => unitDisc
      (Sum.elim (fun _ => none) (fun _ => some (𝟙_ (Center C)).2) f) :=
    funext fun f => by cases f <;> rfl
  obtain ⟨x, hx⟩ : ∃ x : closedTriangle.space k (fun _ => 𝟙_ (Center C)), x ≠ 0 := by
    unfold DiscClosure.space
    rw [hb]
    exact exists_ne_zero_extendedStateSpace_unitDisc k _ _ _ _
  have h0 : (c - 1) • x = 0 := by
    rw [sub_smul, one_smul, sub_eq_zero]
    exact (LinearMap.congr_fun h x).symm.trans (LinearMap.congr_fun he x)
  exact hx ((smul_eq_zero.1 h0).resolve_left (sub_ne_zero.2 hc))

end ClosedTriangle

end TuraevViro.ProjectorSanity
