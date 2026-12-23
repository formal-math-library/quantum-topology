/-
Existence of the skein modular functor from the handles.
-/
import Canon.DefectTQFT.Proofs.RT.Existence
import Canon.TopologicalTheories.ConformalBlocks.AndersenUeno.Proofs.Readout.Sphere
import Canon.TopologicalTheories.ConformalBlocks.AndersenUeno.Proofs.Skein.Spheres
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Skein.Proofs.Functor
import Canon.Lemmas.QuantisationTheory.SkeinFunctor.Proofs.LevelAnomaly

/-!
# The modular functor of Turaev's construction

For a modular category the field theory of Reshetikhin and Turaev gives the functor and the
isomorphisms of disjoint unions of a modular functor on labelled marked surfaces.  The glueing
isomorphisms are the inverses of the sums of the maps of handle cobordisms.  The theorems here put
the modular functor together from properties of these maps; the spheres are read off from
`FarTopology.ConformalBlocks.Skein.nonempty_readout`.

## Main definitions

* `FarTopology.ConformalBlocks.IsHandleGlueing`: an isomorphism which is on each summand the
  inverse of the map of a handle cobordism.
* `FarTopology.ConformalBlocks.HandleLaws`: the properties of these isomorphisms which a modular
  functor needs.

## Main results

* `FarTopology.ConformalBlocks.exists_isTuraevModularFunctor`: the functor of a modular category.
* `FarTopology.ConformalBlocks.exists_isSkeinModularFunctor`: that of `SU(N)` at level `K`.
-/

open AlgebraicTopology BordismB BordismB.MarkedSurface CategoryTheory DGGPR MonoidalCategory Set
open scoped Manifold ContDiff TensorProduct DirectSum

noncomputable section

universe u

namespace FarTopology.ConformalBlocks

variable {C : Type u} [Category.{0} C] [MonoidalCategory C] [RightRigidCategory C] {Λ : Type}
  [ModularFunctor.LabelSet Λ] [Finite Λ] {col : Λ → C} {δ : ∀ S, SurfaceDecoration S}
  {obj : DecoratedSurface C → ModuleCat.{0} ℂ}
  {map : ∀ {S T : DecoratedSurface C}, DecoratedCobordism S T → (obj S ⟶ obj T)}
  {μ : ∀ S T : DecoratedSurface C, obj S ⊗ obj T ≅ obj (S.sum T)}
  {ε : 𝟙_ (ModuleCat.{0} ℂ) ≅ obj DecoratedSurface.empty}
  (φ : ∀ a : Λ, col a ≅ (col (ModularFunctor.LabelSet.dual a))ᘁ)
  (hZ : IsGraphFunctor obj map μ ε)
  (hfin : ∀ X : Labeled Λ, Module.Finite ℂ (obj (decorationOf δ col X)))

open Classical in
/-- The isomorphism `e` of the glueing `G` includes the summand of each label by a cobordism of
the handle. -/
def IsHandleGlueing {S S' : MarkedSurface} {p q : S.points}
    {c : Module.RaySpace (TangentSpace (𝓡 2) (p : S.surface.carrier)) →
      Module.RaySpace (TangentSpace (𝓡 2) (q : S.surface.carrier))}
    (G : S.Glueing p q c S') (l : S'.points → Λ)
    (e : (morphismFunctor hZ hfin).obj (Labeled.mk S' l) ≃ₗ[ℂ]
      ⨁ a : Λ, (morphismFunctor hZ hfin).obj (Labeled.mk S (G.label l a))) : Prop :=
  ∀ a : Λ, ∃ M : DecoratedCobordism (decorationOf δ col (Labeled.mk S (G.label l a)))
      (decorationOf δ col (Labeled.mk S' l)),
    IsHandleCobordism G (δ := δ S) (δ' := δ S') (col := fun x => col (G.label l a x))
      (col' := fun y => col (l y))
      (eqToHom (congrArg col (G.label_left l a)) ≫ (φ a).hom ≫
        eqToHom (congrArg (fun b => (col b)ᘁ) (G.label_right l a).symm)) M ∧
    ∀ y, e.symm (DirectSum.lof ℂ Λ
        (fun b => (morphismFunctor hZ hfin).obj (Labeled.mk S (G.label l b))) a y) =
      (map M).hom y

/-- The properties of the handles of a graph functor which make it a modular functor, beside
the dimensions of the spheres. -/
structure HandleLaws : Prop where
  /-- Every glueing has an isomorphism given by handles. -/
  exists_glueing {S S' : MarkedSurface} {p q : S.points}
    {c : Module.RaySpace (TangentSpace (𝓡 2) (p : S.surface.carrier)) →
      Module.RaySpace (TangentSpace (𝓡 2) (q : S.surface.carrier))}
    (G : S.Glueing p q c S') (l : S'.points → Λ) : ∃ e, IsHandleGlueing φ hZ hfin G l e
  /-- Handles respect the glueing of morphisms. -/
  natural {S S' T T' : MarkedSurface} {p q : S.points} {p₂ q₂ : T.points}
    {c : Module.RaySpace (TangentSpace (𝓡 2) (p : S.surface.carrier)) →
      Module.RaySpace (TangentSpace (𝓡 2) (q : S.surface.carrier))}
    {c₂ : Module.RaySpace (TangentSpace (𝓡 2) (p₂ : T.surface.carrier)) →
      Module.RaySpace (TangentSpace (𝓡 2) (q₂ : T.surface.carrier))}
    (G : S.Glueing p q c S') (G₂ : T.Glueing p₂ q₂ c₂ T') (l : S'.points → Λ)
    (l₂ : T'.points → Λ) (f' : Labeled.mk S' l ⟶ Labeled.mk T' l₂)
    (f : ∀ a, Labeled.mk S (G.label l a) ⟶ Labeled.mk T (G₂.label l₂ a))
    (hf : ∀ a, G.IsGluedMorphism G₂ (f a).toMorphism f'.toMorphism)
    {e e₂} (he : IsHandleGlueing φ hZ hfin G l e) (he₂ : IsHandleGlueing φ hZ hfin G₂ l₂ e₂)
    (x : (morphismFunctor hZ hfin).obj (Labeled.mk S' l)) (a : Λ) :
    e₂ ((morphismFunctor hZ hfin).map f' x) a = (morphismFunctor hZ hfin).map (f a) (e x a)
  /-- Handles do not depend on the glueing map. -/
  glueingMap {S S' S'' : MarkedSurface} {p q : S.points}
    {c c₂ : Module.RaySpace (TangentSpace (𝓡 2) (p : S.surface.carrier)) →
      Module.RaySpace (TangentSpace (𝓡 2) (q : S.surface.carrier))}
    (G : S.Glueing p q c S') (G₂ : S.Glueing p q c₂ S'') (l : S'.points → Λ)
    (l₂ : S''.points → Λ) (f' : Labeled.mk S' l ⟶ Labeled.mk S'' l₂)
    (ι : ∀ a, Labeled.mk S (G.label l a) ⟶ Labeled.mk S (G₂.label l₂ a))
    (hι : ∀ a, (ι a).toMorphism = Morphism.id S)
    (hf : G.IsGluedMorphism G₂ (Morphism.id S) f'.toMorphism)
    {e e₂} (he : IsHandleGlueing φ hZ hfin G l e) (he₂ : IsHandleGlueing φ hZ hfin G₂ l₂ e₂)
    (x : (morphismFunctor hZ hfin).obj (Labeled.mk S' l)) (a : Λ) :
    e₂ ((morphismFunctor hZ hfin).map f' x) a = (morphismFunctor hZ hfin).map (ι a) (e x a)
  /-- Handles respect disjoint unions, the glued surface first. -/
  sum_left {S S' T : MarkedSurface} {p q : S.points}
    {c : Module.RaySpace (TangentSpace (𝓡 2) (p : S.surface.carrier)) →
      Module.RaySpace (TangentSpace (𝓡 2) (q : S.surface.carrier))}
    {c' : Module.RaySpace (TangentSpace (𝓡 2) (S.sumInl T p : (S.union T).surface.carrier)) →
      Module.RaySpace (TangentSpace (𝓡 2) (S.sumInl T q : (S.union T).surface.carrier))}
    (G : S.Glueing p q c S')
    (G' : (S.union T).Glueing (S.sumInl T p) (S.sumInl T q) c' (S'.union T)) (l : S'.points → Λ)
    (m : T.points → Λ)
    (ι : ∀ a, Labeled.mk (S.union T) (G'.label ((Labeled.mk S' l).sum (Labeled.mk T m)).label a) ⟶
      (Labeled.mk S (G.label l a)).sum (Labeled.mk T m))
    (hι : ∀ a, (ι a).toMorphism = Morphism.id (S.union T))
    (hG : ∀ y, G'.collapse y = Sum.map G.collapse id y)
    {e e'} (he : IsHandleGlueing φ hZ hfin G l e)
    (he' : IsHandleGlueing φ hZ hfin G' ((Labeled.mk S' l).sum (Labeled.mk T m)).label e')
    (x : (morphismFunctor hZ hfin).obj ((Labeled.mk S' l).sum (Labeled.mk T m))) (a : Λ) :
    unionEquiv hZ hfin (Labeled.mk S (G.label l a)) (Labeled.mk T m)
        ((morphismFunctor hZ hfin).map (ι a) (e' x a)) =
      TensorProduct.map
        (DirectSum.component ℂ Λ
          (fun b => (morphismFunctor hZ hfin).obj (Labeled.mk S (G.label l b))) a ∘ₗ e.toLinearMap)
        LinearMap.id (unionEquiv hZ hfin (Labeled.mk S' l) (Labeled.mk T m) x)
  /-- Handles respect disjoint unions, the glued surface second. -/
  sum_right {S S' T : MarkedSurface} {p q : S.points}
    {c : Module.RaySpace (TangentSpace (𝓡 2) (p : S.surface.carrier)) →
      Module.RaySpace (TangentSpace (𝓡 2) (q : S.surface.carrier))}
    {c' : Module.RaySpace (TangentSpace (𝓡 2) (T.sumInr S p : (T.union S).surface.carrier)) →
      Module.RaySpace (TangentSpace (𝓡 2) (T.sumInr S q : (T.union S).surface.carrier))}
    (G : S.Glueing p q c S')
    (G' : (T.union S).Glueing (T.sumInr S p) (T.sumInr S q) c' (T.union S')) (l : S'.points → Λ)
    (m : T.points → Λ)
    (ι : ∀ a, Labeled.mk (T.union S) (G'.label ((Labeled.mk T m).sum (Labeled.mk S' l)).label a) ⟶
      (Labeled.mk T m).sum (Labeled.mk S (G.label l a)))
    (hι : ∀ a, (ι a).toMorphism = Morphism.id (T.union S))
    (hG : ∀ y, G'.collapse y = Sum.map id G.collapse y)
    {e e'} (he : IsHandleGlueing φ hZ hfin G l e)
    (he' : IsHandleGlueing φ hZ hfin G' ((Labeled.mk T m).sum (Labeled.mk S' l)).label e')
    (x : (morphismFunctor hZ hfin).obj ((Labeled.mk T m).sum (Labeled.mk S' l))) (a : Λ) :
    unionEquiv hZ hfin (Labeled.mk T m) (Labeled.mk S (G.label l a))
        ((morphismFunctor hZ hfin).map (ι a) (e' x a)) =
      TensorProduct.map LinearMap.id
        (DirectSum.component ℂ Λ
          (fun b => (morphismFunctor hZ hfin).obj (Labeled.mk S (G.label l b))) a ∘ₗ e.toLinearMap)
        (unionEquiv hZ hfin (Labeled.mk T m) (Labeled.mk S' l) x)
  /-- Two handles may be added in either order. -/
  comm {S S₁ S₂ S₁₂ : MarkedSurface} {p q a b : S.points} {a₁ b₁ : S₁.points}
    {p₂ q₂ : S₂.points}
    {c : Module.RaySpace (TangentSpace (𝓡 2) (p : S.surface.carrier)) →
      Module.RaySpace (TangentSpace (𝓡 2) (q : S.surface.carrier))}
    {d : Module.RaySpace (TangentSpace (𝓡 2) (a : S.surface.carrier)) →
      Module.RaySpace (TangentSpace (𝓡 2) (b : S.surface.carrier))}
    {d₁ : Module.RaySpace (TangentSpace (𝓡 2) (a₁ : S₁.surface.carrier)) →
      Module.RaySpace (TangentSpace (𝓡 2) (b₁ : S₁.surface.carrier))}
    {c₂ : Module.RaySpace (TangentSpace (𝓡 2) (p₂ : S₂.surface.carrier)) →
      Module.RaySpace (TangentSpace (𝓡 2) (q₂ : S₂.surface.carrier))}
    (G₁ : S.Glueing p q c S₁) (G₁₂ : S₁.Glueing a₁ b₁ d₁ S₁₂) (G₂ : S.Glueing a b d S₂)
    (G₂₁ : S₂.Glueing p₂ q₂ c₂ S₁₂) (l : S₁₂.points → Λ)
    (ι : ∀ i j, Labeled.mk S (G₁.label (G₁₂.label l j) i) ⟶
      Labeled.mk S (G₂.label (G₂₁.label l i) j))
    (hι : ∀ i j, (ι i j).toMorphism = Morphism.id S)
    (ha : G₁.collapse a₁ = a) (hb : G₁.collapse b₁ = b) (hp : G₂.collapse p₂ = p)
    (hq : G₂.collapse q₂ = q)
    (hG : ∀ y ∉ Set.range G₁₂.seam, G₁₂.collapse y ∉ Set.range G₁.seam →
      G₁.collapse (G₁₂.collapse y) = G₂.collapse (G₂₁.collapse y))
    (i j : Λ) {e₁ e₁₂ e₂ e₂₁} (he₁ : IsHandleGlueing φ hZ hfin G₁ (G₁₂.label l j) e₁)
    (he₁₂ : IsHandleGlueing φ hZ hfin G₁₂ l e₁₂)
    (he₂ : IsHandleGlueing φ hZ hfin G₂ (G₂₁.label l i) e₂)
    (he₂₁ : IsHandleGlueing φ hZ hfin G₂₁ l e₂₁)
    (x : (morphismFunctor hZ hfin).obj (Labeled.mk S₁₂ l)) :
    (morphismFunctor hZ hfin).map (ι i j) (e₁ (e₁₂ x j) i) = e₂ (e₂₁ x i) j
variable {φ hZ hfin}

variable (hone : ∀ (P : Finset (ClosedOrientedManifold.sphere 2).carrier)
    (r : ∀ x : P, Module.RaySpace
      (TangentSpace (𝓡 2) (x : (ClosedOrientedManifold.sphere 2).carrier)))
    (l : P → Λ) (x : P), (∀ z : P, z = x) →
      (l x = ModularFunctor.LabelSet.one →
          Module.finrank ℂ ((morphismFunctor hZ hfin).obj (Labeled.mk (markedSphere P r) l)) = 1) ∧
        (l x ≠ ModularFunctor.LabelSet.one →
          Module.finrank ℂ ((morphismFunctor hZ hfin).obj (Labeled.mk (markedSphere P r) l)) = 0))
  (htwo : ∀ (P : Finset (ClosedOrientedManifold.sphere 2).carrier)
    (r : ∀ x : P, Module.RaySpace
      (TangentSpace (𝓡 2) (x : (ClosedOrientedManifold.sphere 2).carrier)))
    (l : P → Λ) (x y : P), x ≠ y → (∀ z : P, z = x ∨ z = y) →
      (l x = ModularFunctor.LabelSet.dual (l y) →
          Module.finrank ℂ ((morphismFunctor hZ hfin).obj (Labeled.mk (markedSphere P r) l)) = 1) ∧
        (l x ≠ ModularFunctor.LabelSet.dual (l y) →
          Module.finrank ℂ ((morphismFunctor hZ hfin).obj (Labeled.mk (markedSphere P r) l)) = 0))

/-- The modular functor of handles which satisfy the laws. -/
def HandleLaws.modularFunctor (h : HandleLaws φ hZ hfin) : BordismB.ModularFunctor Λ where
  toFunctor := morphismFunctor hZ hfin
  unionIso := unionEquiv hZ hfin
  unionIso_map := unionEquiv_map hZ hfin
  unionIso_assoc := unionEquiv_assoc hZ hfin
  glueIso G l := (h.exists_glueing G l).choose
  glueIso_map G G₂ l l₂ f' f hf x a :=
    h.natural G G₂ l l₂ f' f hf (h.exists_glueing G l).choose_spec
      (h.exists_glueing G₂ l₂).choose_spec x a
  glueIso_glueingMap G G₂ l l₂ f' ι hι hf x a :=
    h.glueingMap G G₂ l l₂ f' ι hι hf (h.exists_glueing G l).choose_spec
      (h.exists_glueing G₂ l₂).choose_spec x a
  glueIso_sum_left G G' l m ι hι hG x a :=
    h.sum_left G G' l m ι hι hG (h.exists_glueing G l).choose_spec
      (h.exists_glueing G' _).choose_spec x a
  glueIso_sum_right G G' l m ι hι hG x a :=
    h.sum_right G G' l m ι hι hG (h.exists_glueing G l).choose_spec
      (h.exists_glueing G' _).choose_spec x a
  glueIso_comm G₁ G₁₂ G₂ G₂₁ l ι hι ha hb hp hq hG x i j :=
    h.comm G₁ G₁₂ G₂ G₂₁ l ι hι ha hb hp hq hG i j (h.exists_glueing G₁ _).choose_spec
      (h.exists_glueing G₁₂ _).choose_spec (h.exists_glueing G₂ _).choose_spec
      (h.exists_glueing G₂₁ _).choose_spec x
  finrank_empty X hX :=
    haveI := hX
    finrank_morphismFunctor_of_isEmpty hZ hfin X
  finrank_sphere_one := hone
  finrank_sphere_two := htwo

section Turaev

variable [BraidedCategory C] [Preadditive C] [Linear ℂ C] {θ : 𝟭 C ≅ 𝟭 C} {D : ℂ}

/-- **Handles which satisfy the laws give Turaev's modular functor.** -/
theorem HandleLaws.isTuraevModularFunctor (hG : ReshetikhinTuraev.IsGraphTQFT ℂ θ D obj map μ ε)
    (h : HandleLaws φ hZ hfin) : IsTuraevModularFunctor θ D col (h.modularFunctor hone htwo) :=
  ⟨obj, map, μ, ε, hG, δ, fun _ => LinearEquiv.refl ℂ _, φ,
    fun _ _ f => exists_map_morphismFunctor_eq hZ hfin f,
    fun X Y => exists_unionEquiv_symm_eq hZ hfin X Y,
    fun G l a => (h.exists_glueing G l).choose_spec a⟩

open Classical in
/-- **A modular category has a modular functor of Turaev's construction** as soon as its colours
have the invariants of short words of simple objects and the handles of its field theory satisfy
the laws: the theory, framing vectors, label isomorphisms and spheres are supplied here. -/
theorem exists_isTuraevModularFunctor {C : Type 1} [Category.{0} C] [Preadditive C] [Linear ℂ C]
    [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {D : ℂ}
    {col : Λ → C} (hθ : TensorCat.IsModular ℂ θ) (hD : D ^ 2 = TensorCat.premodularDim ℂ θ)
    (hdual : ∀ a, Nonempty (col a ≅ (col (ModularFunctor.LabelSet.dual a))ᘁ))
    (hunit : ∀ a, Module.finrank ℂ (𝟙_ C ⟶ TensorCat.tensorWord [col a]) =
      if a = ModularFunctor.LabelSet.one then 1 else 0)
    (hpair : ∀ a b, Module.finrank ℂ (𝟙_ C ⟶ TensorCat.tensorWord [col a, col b]) =
      if a = ModularFunctor.LabelSet.dual b then 1 else 0)
    (hlaws : ∀ (δ : ∀ S, SurfaceDecoration S) (obj : DecoratedSurface C → ModuleCat.{0} ℂ)
      (map : ∀ {S T : DecoratedSurface C}, DecoratedCobordism S T → (obj S ⟶ obj T))
      (μ : ∀ S T : DecoratedSurface C, obj S ⊗ obj T ≅ obj (S.sum T))
      (ε : 𝟙_ (ModuleCat.{0} ℂ) ≅ obj DecoratedSurface.empty)
      (hG : ReshetikhinTuraev.IsGraphTQFT ℂ θ D obj map μ ε)
      (φ : ∀ a, col a ≅ (col (ModularFunctor.LabelSet.dual a))ᘁ)
      (hfin : ∀ X : Labeled Λ, Module.Finite ℂ (obj (decorationOf δ col X))),
      HandleLaws φ hG.1 hfin) :
    ∃ V : BordismB.ModularFunctor Λ, IsTuraevModularFunctor θ D col V := by
  obtain ⟨rigid⟩ := hθ.1.1.rigid
  obtain ⟨a, rfl⟩ := hθ.1.1.abelian
  have := hθ.1.1.monoidalPreadditiveB
  have : MonoidalLinear ℂ C := hθ.1.1.monoidalLinear
  let : RigidCategory C :=
    { toRightRigidCategory := ‹RightRigidCategory C›
      toLeftRigidCategory := rigid.toLeftRigidCategory }
  obtain ⟨_, -⟩ := hθ.2
  have := Fintype.ofFinite (TensorCat.SimpleClass C)
  obtain ⟨obj, map, μ, ε, hG, hfin⟩ := DefectTQFT.RT.exists_isGraphTQFT hθ hD
  have hray : ∀ (S : MarkedSurface) (p : S.points),
      Nonempty {v : TangentSpace (𝓡 2) (p : S.surface.carrier) //
        ∃ h : v ≠ 0, rayOfNeZero ℝ v h = S.ray p} := fun S p => by
    induction S.ray p using Module.Ray.ind with
    | h v hv => exact ⟨⟨v, hv, rfl⟩⟩
  let δ : ∀ S, SurfaceDecoration S := fun S p => (hray S p).some
  exact ⟨_, (hlaws δ obj map μ ε hG (fun a => (hdual a).some)
    fun X => hfin _).isTuraevModularFunctor
      (fun P r l x hx => Skein.finrank_sphere_one _
        (fun l => Skein.nonempty_readout hθ hD hG δ col l) hunit P r l x hx)
      (fun P r l x y hxy h => Skein.finrank_sphere_two _
        (fun l => Skein.nonempty_readout hθ hD hG δ col l) hpair P r l x y hxy h) hG⟩

end Turaev

/-- **The skein modular functor of `SU(N)` at level `K` exists** as soon as the handles of
its field theory satisfy the laws. -/
theorem exists_isSkeinModularFunctor {N K : ℕ} (hN : 2 ≤ N) (hK : 1 ≤ K)
    (hlaws : let x := levelFraming N K
      let s := levelParameter N K
      let θ := TensorCat.additiveTwist (Homfly.SUNSkeinCategory.twist (k := ℂ) (N := N) x s)
      let col := fun a : LevelLabel hN K =>
        (TensorCat.additiveCompletion.embedding (Homfly.SUNSkeinCategory ℂ N x s)).obj
          (Homfly.SUNSkeinCategory.young x s a.diagram)
      ∀ (δ : ∀ S, SurfaceDecoration S) (obj : DecoratedSurface _ → ModuleCat.{0} ℂ)
        (map : ∀ {S T : DecoratedSurface _}, DecoratedCobordism S T → (obj S ⟶ obj T))
        (μ : ∀ S T : DecoratedSurface _, MonoidalCategory.tensorObj (obj S) (obj T) ≅ obj (S.sum T))
        (ε : 𝟙_ (ModuleCat.{0} ℂ) ≅ obj DecoratedSurface.empty)
        (hG : ReshetikhinTuraev.IsGraphTQFT ℂ θ (positiveRoot (TensorCat.premodularDim ℂ θ) : ℂ)
          obj map μ ε)
        (φ : ∀ a, col a ≅ (col (ModularFunctor.LabelSet.dual a))ᘁ)
        (hfin : ∀ X : Labeled (LevelLabel hN K), Module.Finite ℂ (obj (decorationOf δ col X))),
        HandleLaws φ hG.1 hfin) :
    ∃ V : BordismB.ModularFunctor (LevelLabel hN K), IsSkeinModularFunctor hN K V :=
  exists_isTuraevModularFunctor (QuantisationTheory.SkeinFunctor.isModular_levelTwist hN hK)
    (QuantisationTheory.SkeinFunctor.sq_positiveRoot_levelTwist hN hK).2
    (QuantisationTheory.SkeinFunctor.nonempty_levelColour_iso_dual hK)
    (QuantisationTheory.SkeinFunctor.finrank_unit_levelColour hK)
    (QuantisationTheory.SkeinFunctor.finrank_unit_levelColour_pair hK) hlaws

end FarTopology.ConformalBlocks

end
