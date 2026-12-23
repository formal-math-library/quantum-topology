import Canon.Topology.Category.GSpace.Basic
import Mathlib.Topology.Instances.ZMod
import Mathlib.Topology.Algebra.Group.Quotient

universe u v w

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonoidalClosed Simplicial
open MulAction
open scoped Pointwise

namespace GSpaceBasicSanity

/-- The stabilizer of the north pole `e₂` of `ℝ³` under a group `R` of linear automorphisms (e.g.
the rotations) consists of the elements fixing the axis `ℝ e₂` pointwise.
Catalogue: ht-def-isotropy-group-stabilizer. -/
theorem stabilizer_northPole (R : Subgroup ((Fin 3 → ℝ) ≃ₗ[ℝ] (Fin 3 → ℝ))) (g : R) :
    g ∈ stabilizer R (Pi.single 2 1 : Fin 3 → ℝ) ↔
      ∀ t : ℝ, (g : (Fin 3 → ℝ) ≃ₗ[ℝ] (Fin 3 → ℝ)) (t • Pi.single 2 1) = t • Pi.single 2 1 := by
  rw [mem_stabilizer_iff]
  constructor
  · intro h t
    have h' : (g : (Fin 3 → ℝ) ≃ₗ[ℝ] (Fin 3 → ℝ)) (Pi.single 2 1) = Pi.single 2 1 := h
    rw [map_smul, h']
  · intro h
    have h1 := h 1
    rw [one_smul] at h1
    exact h1

/-- The orbit type is constant along orbits: `(G_{gx}) = (G_x)`.
Catalogue: ht-def-orbit-type-stratification. -/
theorem orbitType_smul {G : Type u} {X : Type v} [Group G] [MulAction G X] (g : G) (x : X) :
    orbitType G X (g • x) = orbitType G X x := by
  refine Quotient.sound (orbitRel_apply.2 (mem_orbit_iff.2 ⟨ConjAct.toConjAct g, ?_⟩))
  rw [stabilizer_smul_eq_stabilizer_map_conj, Subgroup.pointwise_smul_def]
  congr 1

/-- The stratum of the whole group is the fixed-point set: `X_(G) = X^G`.
Catalogue: ht-def-orbit-type-stratification. -/
theorem orbitTypeStratum_top {G : Type u} {X : Type v} [Group G] [MulAction G X] :
    orbitTypeStratum G X ⊤ = fixedPoints G X := by
  ext x
  constructor
  · intro h
    obtain ⟨c, hc⟩ := Quotient.exact (h : orbitType G X x = Quotient.mk _ ⊤)
    have hc' : c • (⊤ : Subgroup G) = stabilizer G x := hc
    rw [(inferInstance : (⊤ : Subgroup G).Normal).conjAct c] at hc'
    exact mem_fixedPoints.2 fun g => mem_stabilizer_iff.1 (hc' ▸ Subgroup.mem_top g)
  · intro h
    have hs : stabilizer G x = ⊤ :=
      (Subgroup.eq_top_iff' _).2 fun g => mem_stabilizer_iff.2 (mem_fixedPoints.1 h g)
    change Quotient.mk _ (stabilizer G x) = _
    rw [hs]

/-- `S₃` acting on `{0, 1, 2}`: the point `1` lies in the stratum of `G_0`, although `G_1 ≠ G_0`.
Catalogue: ht-def-orbit-type-stratification. -/
theorem one_mem_orbitTypeStratum_perm :
    (1 : Fin 3) ∈ orbitTypeStratum (Equiv.Perm (Fin 3)) (Fin 3)
      (stabilizer (Equiv.Perm (Fin 3)) (0 : Fin 3)) := by
  have h : Equiv.swap (0 : Fin 3) 1 • (0 : Fin 3) = 1 := by decide
  change orbitType _ _ (1 : Fin 3) = orbitType _ _ (0 : Fin 3)
  rw [← h, orbitType_smul]

/-- `S₃` acting on `{0, 1, 2}`: the point `0` is not in the free stratum `X_(e)`.
Catalogue: ht-def-orbit-type-stratification. -/
theorem zero_not_mem_orbitTypeStratum_bot :
    (0 : Fin 3) ∉ orbitTypeStratum (Equiv.Perm (Fin 3)) (Fin 3) ⊥ := by
  intro h
  obtain ⟨c, hc⟩ := Quotient.exact (h : orbitType _ _ (0 : Fin 3) = Quotient.mk _ ⊥)
  have hc' : c • (⊥ : Subgroup (Equiv.Perm (Fin 3))) = stabilizer _ (0 : Fin 3) := hc
  rw [(inferInstance : (⊥ : Subgroup (Equiv.Perm (Fin 3))).Normal).conjAct c] at hc'
  have hs : Equiv.swap (1 : Fin 3) 2 ∈ stabilizer (Equiv.Perm (Fin 3)) (0 : Fin 3) := by
    rw [mem_stabilizer_iff, Equiv.Perm.smul_def]; decide
  rw [← hc', Subgroup.mem_bot] at hs
  exact absurd hs (by decide)

/-- A free `G`-space has empty singular subspace.
Catalogue: ht-def-singular-subspace-of-a-g-space. -/
theorem singularSubspace_eq_empty_of_free {G : Type u} {X : Type v} [Group G] [MulAction G X]
    [IsCancelSMul G X] : singularSubspace G X = ∅ :=
  Set.ext fun x => ⟨fun hx => (hx : stabilizer G x ≠ ⊥)
    (isCancelSMul_iff_stabilizer_eq_bot.1 inferInstance x),
    fun h => ((Set.mem_empty_iff_false x).1 h).elim⟩

/-- For the trivial group every isotropy group is trivial, so `SX = ∅`.
Catalogue: ht-def-singular-subspace-of-a-g-space. -/
theorem singularSubspace_of_subsingleton {G : Type u} {X : Type v} [Group G] [Subsingleton G]
    [MulAction G X] : singularSubspace G X = ∅ :=
  Set.ext fun x => ⟨fun hx => (hx : stabilizer G x ≠ ⊥) (Subgroup.eq_bot_of_subsingleton _),
    fun h => ((Set.mem_empty_iff_false x).1 h).elim⟩

/-- `S₃` acting on `{0, 1, 2}`: every point is singular (fixed by a transposition), although no
point is fixed by all of `S₃`.
Catalogue: ht-def-singular-subspace-of-a-g-space. -/
theorem singularSubspace_perm : singularSubspace (Equiv.Perm (Fin 3)) (Fin 3) = Set.univ := by
  refine Set.eq_univ_of_forall fun x => ?_
  change stabilizer _ x ≠ ⊥
  intro hx
  have h : Equiv.swap (x + 1) (x + 2) ∈ stabilizer (Equiv.Perm (Fin 3)) x := by
    rw [mem_stabilizer_iff, Equiv.Perm.smul_def]; fin_cases x <;> decide
  rw [hx, Subgroup.mem_bot] at h
  revert h; fin_cases x <;> decide

section Coinduced

variable {G : Type u} [Group G] [TopologicalSpace G] [ContinuousMul G] {Y : Type v}
  [TopologicalSpace Y] [MulAction (⊤ : Subgroup G) Y]

/-- For `H = G`, evaluation at `1` is equivariant: `(γ f)(1) = γ f(1)`.
Catalogue: ht-con-coinduced-space. -/
theorem coinduced_top_eval_smul (γ : G) (f : CoinducedSpace G ⊤ Y) :
    (γ • f).1 1 = (⟨γ, Subgroup.mem_top γ⟩ : (⊤ : Subgroup G)) • f.1 1 := by
  have h := f.2 ⟨γ, Subgroup.mem_top γ⟩ 1
  rw [one_mul] at h
  exact (congrArg f.1 (mul_one γ⁻¹)).trans h

omit [ContinuousMul G] in
/-- For `H = G`, a point of `map_G(G, Y)` is determined by its value at `1`: `f(g) = g⁻¹ f(1)`.
Catalogue: ht-con-coinduced-space. -/
theorem coinduced_top_apply (f : CoinducedSpace G ⊤ Y) (g : G) :
    f.1 g = (⟨g⁻¹, Subgroup.mem_top _⟩ : (⊤ : Subgroup G)) • f.1 1 := by
  have h := f.2 ⟨g⁻¹, Subgroup.mem_top _⟩ 1
  simp only [one_mul, inv_inv] at h
  exact h

end Coinduced

section Based

variable {G : Type} [Group G] [TopologicalSpace G]

/-- The one-point based `K`-space. -/
def pointK (K : Subgroup G) : BasedGSpace K where
  carrier := PUnit
  base := PUnit.unit
  smul_base _ := rfl

/-- `S⁰ = {false, true}` based at `false`, with the trivial action of `⊥`. -/
def sphereZeroBot (G : Type) [Group G] [TopologicalSpace G] : BasedGSpace (⊥ : Subgroup G) where
  carrier := Bool
  mulAction := { smul := fun _ b => b, one_smul := fun _ => rfl, mul_smul := fun _ _ _ => rfl }
  continuousSMul := @ContinuousSMul.mk _ _ (_) _ _ continuous_snd
  base := false
  smul_base _ := rfl

variable [IsTopologicalGroup G] [LocallyCompactSpace G]

/-- `G₊ ∧_K ∗ = ∗`: the based induced space of the point is a point.
Catalogue: ht-not-based-induced-and-coinduced-g-space-notation. -/
theorem induced_point_subsingleton (K : Subgroup G) :
    Subsingleton (BasedGSpace.induced K (pointK K)).carrier := by
  have hall : ∀ a : InducedSpace G K PUnit,
      ∃ g : G, a = g • InducedSpace.incl K PUnit PUnit.unit := fun a =>
    Quot.induction_on a fun p => ⟨p.1, congrArg (Quot.mk _) (Prod.ext (mul_one p.1).symm rfl)⟩
  exact ⟨fun a b => Quot.induction_on a fun a => Quot.induction_on b fun b =>
    Quot.sound ⟨hall a, hall b⟩⟩

/-- The point `g ∧ true = g · [1, true]` of `G₊ ∧_e S⁰`. -/
def smashTrue (g : G) : (BasedGSpace.induced ⊥ (sphereZeroBot G)).carrier :=
  @HSMul.hSMul G (BasedGSpace.induced ⊥ (sphereZeroBot G)).carrier _ _ g
    (Quot.mk _ (InducedSpace.incl (⊥ : Subgroup G) (sphereZeroBot G).carrier true))

/-- `G₊ ∧_e S⁰ ≅ G₊`: distinct `g` give distinct points `g ∧ true` of the based induced space.
Catalogue: ht-not-based-induced-and-coinduced-g-space-notation. -/
theorem induced_bot_injective (g₁ g₂ : G) (h : smashTrue g₁ = smashTrue g₂) : g₁ = g₂ := by
  let φ₀ : InducedSpace G ⊥ (sphereZeroBot G).carrier → Option G :=
    Quot.lift (fun p => cond (show Bool from p.2) (some p.1) none) fun a b ⟨k, hk⟩ => by
      subst hk
      have hk1 : (k : G) = 1 := Subgroup.mem_bot.1 k.2
      change cond (show Bool from a.2) (some a.1) none =
        cond (show Bool from a.2) (some (a.1 * (k : G)⁻¹)) none
      rw [hk1, inv_one, mul_one]
  let φ : (BasedGSpace.induced ⊥ (sphereZeroBot G)).carrier → Option G :=
    Quot.lift φ₀ fun a b ⟨⟨g, hg⟩, g', hg'⟩ => by subst hg; subst hg'; rfl
  have h' : some (g₁ * 1) = some (g₂ * 1) := congrArg φ h
  simp only [mul_one, Option.some.injEq] at h'
  exact h'

/-- `F_G(G₊, Y) ≅ Y`: for `K = G`, evaluation at `1` is onto `Y`.
Catalogue: ht-not-based-induced-and-coinduced-g-space-notation. -/
theorem coinduced_top_eval_surjective (Y : BasedGSpace (⊤ : Subgroup G)) (y : Y.carrier) :
    ∃ f : (BasedGSpace.coinduced ⊤ Y).carrier, f.1 1 = y := by
  refine ⟨Subtype.mk ⟨fun g => (⟨g⁻¹, Subgroup.mem_top _⟩ : (⊤ : Subgroup G)) • y, ?_⟩
    fun h g => ?_, ?_⟩
  · exact (continuous_inv.subtype_mk _).smul continuous_const
  · change (⟨(g * (h : G)⁻¹)⁻¹, Subgroup.mem_top _⟩ : (⊤ : Subgroup G)) • y =
      h • ((⟨g⁻¹, Subgroup.mem_top _⟩ : (⊤ : Subgroup G)) • y)
    rw [smul_smul]
    congr 1
    exact Subtype.ext (by simp only [mul_inv_rev, inv_inv, Subgroup.coe_mul])
  · change (⟨(1 : G)⁻¹, Subgroup.mem_top _⟩ : (⊤ : Subgroup G)) • y = y
    have h1 : (⟨(1 : G)⁻¹, Subgroup.mem_top _⟩ : (⊤ : Subgroup G)) = 1 := Subtype.ext inv_one
    rw [h1, one_smul]

/-- `F_G(G₊, Y) ≅ Y` is equivariant: evaluation at `1` satisfies `(γ f)(1) = γ f(1)`.
Catalogue: ht-not-based-induced-and-coinduced-g-space-notation. -/
theorem basedCoinduced_top_eval_smul (Y : BasedGSpace (⊤ : Subgroup G)) (γ : G)
    (f : (BasedGSpace.coinduced ⊤ Y).carrier) :
    (γ • f).1 1 = (⟨γ, Subgroup.mem_top γ⟩ : (⊤ : Subgroup G)) • f.1 1 := by
  have h := f.2 ⟨γ, Subgroup.mem_top γ⟩ 1
  rw [one_mul] at h
  exact (congrArg f.1 (mul_one γ⁻¹)).trans h

end Based

/-- The indiscrete two-point space `{false, true}`, trivial action, based at `false`. -/
def indiscreteTwo (G : Type) [Group G] [TopologicalSpace G] : ContAction.Based G :=
  Under.mk (X := ContAction.point G) (Y := ContAction.trivial G (@TopCat.of Bool ⊤))
    (ObjectProperty.homMk
      ⟨@TopCat.ofHom _ Bool _ ⊤ (@ContinuousMap.const _ Bool _ ⊤ false), fun _ => rfl⟩)

/-- The indiscrete two-point space is not weak Hausdorff (`{true}` is not closed). -/
lemma not_weakHausdorff_indiscrete : ¬ @WeakHausdorffSpace.{0} Bool ⊤ := by
  intro h
  have hc := @WeakHausdorffSpace.isClosed_range Bool ⊤ h (CompHaus.of PUnit)
    (@ContinuousMap.const _ Bool _ ⊤ true)
  have ho := @IsClosed.isOpen_compl Bool ⊤ _ hc
  have hfalse : false ∈ (Set.range (@ContinuousMap.const (CompHaus.of PUnit) Bool _ ⊤ true))ᶜ :=
    fun ⟨_, hx⟩ => Bool.noConfusion (show true = false from hx)
  have htrue : true ∈ Set.range (@ContinuousMap.const (CompHaus.of PUnit) Bool _ ⊤ true) :=
    ⟨PUnit.unit, rfl⟩
  rcases (TopologicalSpace.isOpen_top_iff _).1 ho with h0 | h1
  · rw [h0] at hfalse; exact hfalse
  · have ht : true ∈ (Set.range (@ContinuousMap.const (CompHaus.of PUnit) Bool _ ⊤ true))ᶜ := by
      rw [h1]; exact Set.mem_univ true
    exact ht htrue

section TopologicalGCategory

variable {G : Type u} [Group G] [TopologicalSpace G] {C : Type v} [Category.{w} C]
  [HasZeroMorphisms C] [∀ X Y : C, TopologicalSpace (X ⟶ Y)] [∀ X Y : C, MulAction G (X ⟶ Y)]
  [TopologicalGCategory G C]

/-- The equivariant maps `C(X, Y)^G` are closed under composition (the category `C^G`).
Catalogue: ht-def-topological-g-category. -/
theorem comp_mem_fixedPoints {X Y Z : C} {f : X ⟶ Y} {f' : Y ⟶ Z}
    (hf : f ∈ fixedPoints G (X ⟶ Y)) (hf' : f' ∈ fixedPoints G (Y ⟶ Z)) :
    f ≫ f' ∈ fixedPoints G (X ⟶ Z) :=
  mem_fixedPoints.2 fun g => by
    rw [TopologicalGCategory.smul_comp, mem_fixedPoints.1 hf g, mem_fixedPoints.1 hf' g]

/-- Identities are equivariant: `𝟙 X ∈ C(X, X)^G`.
Catalogue: ht-def-topological-g-category. -/
theorem id_mem_fixedPoints (X : C) : 𝟙 X ∈ fixedPoints G (X ⟶ X) :=
  mem_fixedPoints.2 fun g => TopologicalGCategory.smul_id g X

end TopologicalGCategory

/-- Non-instance: with indiscrete hom topologies, a category with an object `X` such that
`0 ≠ 𝟙 X` is not a topological `G`-category, because `C(X, X)` is not weak Hausdorff.
Catalogue: ht-def-topological-g-category. -/
theorem not_topologicalGCategory_indiscrete {G : Type u} [Group G] [TopologicalSpace G]
    {C : Type v} [Category.{w} C] [HasZeroMorphisms C] [∀ X Y : C, MulAction G (X ⟶ Y)]
    (X : C) (h0 : (0 : X ⟶ X) ≠ 𝟙 X) :
    ¬ @TopologicalGCategory G _ _ C _ _ (fun _ _ => ⊤) _ := by
  intro h
  let _ : TopologicalSpace (X ⟶ X) := ⊤
  have hc := @WeakHausdorffSpace.isClosed_range (X ⟶ X) ⊤ (h.weakHausdorff X X)
    (CompHaus.of PUnit.{w + 1}) (ContinuousMap.const _ (𝟙 X))
  have h0' : (0 : X ⟶ X) ∈ (Set.range (ContinuousMap.const (CompHaus.of PUnit.{w + 1}) (𝟙 X)))ᶜ :=
    fun ⟨_, hy⟩ => h0 hy.symm
  rcases (TopologicalSpace.isOpen_top_iff _).1 hc.isOpen_compl with he | hu
  · rw [he] at h0'; exact h0'
  · have h1 : 𝟙 X ∈ (Set.range (ContinuousMap.const (CompHaus.of PUnit.{w + 1}) (𝟙 X)))ᶜ := by
      rw [hu]; trivial
    exact h1 ⟨PUnit.unit, rfl⟩

/-- A finite discrete based `G`-set. -/
structure FinBasedGSet (G : Type) [Group G] where
  /-- The underlying set. -/
  carrier : Type
  [finite : Finite carrier]
  [mulAction : MulAction G carrier]
  /-- The basepoint. -/
  base : carrier
  smul_base : ∀ g : G, g • base = base

attribute [instance] FinBasedGSet.finite FinBasedGSet.mulAction

namespace FinBasedGSet

variable {G : Type} [Group G]

/-- The discrete topology on the underlying set. -/
instance (X : FinBasedGSet G) : TopologicalSpace X.carrier := ⊥

instance (X : FinBasedGSet G) : DiscreteTopology X.carrier := ⟨rfl⟩

/-- A based map, not necessarily equivariant. -/
@[ext]
structure BasedMap (X Y : FinBasedGSet G) where
  /-- The underlying map. -/
  toFun : X.carrier → Y.carrier
  map_base : toFun X.base = Y.base

/-- Finite discrete based `G`-sets and all based maps. -/
instance : Category (FinBasedGSet G) where
  Hom := BasedMap
  id X := ⟨id, rfl⟩
  comp f f' := ⟨f'.toFun ∘ f.toFun, by simp only [Function.comp_apply, f.map_base, f'.map_base]⟩

@[ext]
lemma hom_ext {X Y : FinBasedGSet G} {f f' : X ⟶ Y} (h : f.toFun = f'.toFun) : f = f' :=
  BasedMap.ext h

@[simp] lemma comp_toFun {X Y Z : FinBasedGSet G} (f : X ⟶ Y) (f' : Y ⟶ Z) :
    (f ≫ f').toFun = f'.toFun ∘ f.toFun := rfl

/-- The zero morphism is the constant map at the basepoint. -/
instance : HasZeroMorphisms (FinBasedGSet G) where
  zero _ Y := ⟨⟨fun _ => Y.base, rfl⟩⟩
  comp_zero _ _ := rfl
  zero_comp _ {_ _} f := hom_ext (funext fun _ => f.map_base)

/-- The conjugation action `(g • f)(x) = g • f(g⁻¹ • x)` on based maps. -/
instance (X Y : FinBasedGSet G) : MulAction G (X ⟶ Y) where
  smul g f := ⟨fun x => g • f.toFun (g⁻¹ • x), by
    simp only [X.smul_base, f.map_base, Y.smul_base]⟩
  one_smul f := hom_ext (funext fun x => by
    change (1 : G) • f.toFun ((1 : G)⁻¹ • x) = f.toFun x
    rw [inv_one, one_smul, one_smul])
  mul_smul g g' f := hom_ext (funext fun x => by
    change (g * g') • f.toFun ((g * g')⁻¹ • x) = g • g' • f.toFun (g'⁻¹ • g⁻¹ • x)
    rw [mul_inv_rev, mul_smul, mul_smul])

lemma smul_toFun {X Y : FinBasedGSet G} (g : G) (f : X ⟶ Y) (x : X.carrier) :
    (g • f).toFun x = g • f.toFun (g⁻¹ • x) := rfl

/-- The pointwise (= compact-open, `X` finite discrete) topology on based maps. -/
instance (X Y : FinBasedGSet G) : TopologicalSpace (X ⟶ Y) :=
  .induced (fun f : X ⟶ Y => f.toFun) Pi.topologicalSpace

instance (X Y : FinBasedGSet G) : DiscreteTopology (X ⟶ Y) :=
  Topology.IsEmbedding.discreteTopology
    ⟨Topology.IsInducing.induced (fun f : X ⟶ Y => f.toFun), fun _ _ h => hom_ext h⟩

end FinBasedGSet

/-- The cyclic group `C₂ = Multiplicative (ZMod 2)`, discrete. -/
abbrev C2 : Type := Multiplicative (ZMod 2)

instance : DecidableEq C2 := inferInstanceAs (DecidableEq (ZMod 2))

instance : TopologicalSpace C2 := ⊥

instance : DiscreteTopology C2 := ⟨rfl⟩

/-- `C₂₊ = {∗} ⊔ C₂`, the free based `C₂`-set, based at `none`. -/
def freeC2 : FinBasedGSet C2 where
  carrier := Option C2
  mulAction :=
    { smul := fun g => Option.map (g * ·)
      one_smul := fun x => by
        change Option.map _ x = x
        cases x <;> simp only [Option.map_none, Option.map_some, one_mul]
      mul_smul := fun g g' x => by
        change Option.map _ x = Option.map _ (Option.map _ x)
        cases x <;> simp only [Option.map_none, Option.map_some, mul_assoc] }
  base := none
  smul_base _ := rfl

/-- Instance with a non-trivial action: the finite discrete based `C₂`-sets with all based maps,
the constant maps as zero morphisms, discrete mapping spaces and the conjugation action (the finite
part of HHR's `T_{C₂}`) form a topological `C₂`-category, and the generator moves a based map
`C₂₊ → C₂₊` (so also `0 ≠ 𝟙` there, as `not_topologicalGCategory_indiscrete` needs).
Catalogue: ht-def-topological-g-category. -/
theorem topologicalGCategory_finBasedGSet :
    TopologicalGCategory C2 (FinBasedGSet C2) ∧ ∃ (g : C2) (f : freeC2 ⟶ freeC2), g • f ≠ f := by
  refine ⟨
    { continuousSMul := fun _ _ => ⟨continuous_of_discreteTopology⟩
      compactlyGenerated := fun _ _ => inferInstance
      weakHausdorff := fun _ _ => ⟨fun _ g => (isCompact_range g.continuous).isClosed⟩
      smul_zero := fun g _ Y => FinBasedGSet.hom_ext (funext fun _ => Y.smul_base g)
      smul_id := fun g X => FinBasedGSet.hom_ext (funext fun x => smul_inv_smul g x)
      smul_comp := fun g X Y Z f f' => FinBasedGSet.hom_ext (funext fun x => by
        simp only [FinBasedGSet.comp_toFun, Function.comp_apply, FinBasedGSet.smul_toFun,
          inv_smul_smul])
      continuous_comp := fun X Y Z =>
        @continuous_from_compactlyGenerated _ _ (TopCat.of ((X ⟶ Y) × (Y ⟶ Z))).str _ _
          fun _ k => (continuous_of_discreteTopology (α := (X ⟶ Y) × (Y ⟶ Z))).comp k.2 }, ?_⟩
  let f : freeC2 ⟶ freeC2 := ⟨fun x => x.bind fun a => if a = 1 then some 1 else none, rfl⟩
  refine ⟨Multiplicative.ofAdd 1, f, fun h => ?_⟩
  have h1 := congrArg (fun φ : freeC2 ⟶ freeC2 => φ.toFun (some 1)) h
  change Option.map (Multiplicative.ofAdd 1 * ·)
      ((Option.map ((Multiplicative.ofAdd (1 : ZMod 2))⁻¹ * ·) (some 1)).bind
        fun a : C2 => if a = 1 then some 1 else none) = (some 1 : Option C2) at h1
  revert h1
  decide

/-- `T_G(X, Y)^G = T^G(X, Y)`: a based map of HHR's `T_G` is fixed by the conjugation action iff it
is `G`-equivariant.
Catalogue: ht-def-topological-g-category. -/
theorem arrows_mem_fixedPoints_iff {G : Type u} [Group G] [TopologicalSpace G]
    {X Y : PointedGSpace.Arrows G} (f : X ⟶ Y) :
    f ∈ fixedPoints G (X ⟶ Y) ↔ ∀ (g : G) (x : X.obj.obj.right.obj.V),
      f.1 (ContAction.Based.act X.obj.obj g x) = ContAction.Based.act Y.obj.obj g (f.1 x) := by
  have hinv : ∀ (Z : ContAction.Based G) (g : G) (z : Z.right.obj.V),
      ContAction.Based.act Z g (ContAction.Based.act Z g⁻¹ z) = z := fun Z g z => by
    change (Z.right.obj.ρ g⁻¹ ≫ Z.right.obj.ρ g).hom z = z
    rw [← End.mul_def, ← map_mul, mul_inv_cancel, Action.ρ_one]
    rfl
  have happ : ∀ (g : G) (x : X.obj.obj.right.obj.V), (g • f).1 x =
      ContAction.Based.act Y.obj.obj g (f.1 (ContAction.Based.act X.obj.obj g⁻¹ x)) :=
    fun _ _ => rfl
  constructor
  · intro hf g x
    have h := congrArg (fun φ : X ⟶ Y => φ.1 (ContAction.Based.act X.obj.obj g x))
      (mem_fixedPoints.1 hf g)
    have hinv' := hinv X.obj.obj g⁻¹ x
    rw [inv_inv] at hinv'
    simp only [happ] at h
    rw [hinv'] at h
    exact h.symm
  · intro hf
    refine mem_fixedPoints.2 fun g => Subtype.ext <| ContinuousMap.ext fun x => ?_
    rw [happ, ← hf, hinv]

open SSet in
/-- `δ(c)` is `c` with the trivial action: as a map `BG × Δ⁰ ⟶ C` it is constant at `c`.
Catalogue: ht-con-trivial-group-action. -/
theorem trivialAction_const {G : Type u} [Group G] (C : QCat.{u}) (c : C.obj _⦋0⦌) :
    uncurry ((const c : Δ[0] ⟶ C.obj) ≫ (SSet.trivialAction G C).hom) = const c := by
  change uncurry (const c ≫ curry (snd _ C.obj)) = _
  rw [uncurry_natural_left, uncurry_curry, whiskerLeft_snd, comp_const]

open SSet in
/-- Evaluating `δ` at the vertex of `BG` returns the identity: `ev ∘ δ = 𝟙 C`.
Catalogue: ht-con-trivial-group-action. -/
theorem trivialAction_eval {G : Type u} [Group G] (C : QCat.{u})
    (x : (nerve (SingleObj G)) _⦋0⦌) :
    SSet.trivialAction G C ≫ SSet.localSystemEval _ C x = 𝟙 C :=
  ObjectProperty.hom_ext _ (by
    change curry (snd _ C.obj) ≫ lift (const x) (𝟙 _) ≫ (ihom.ev _).app C.obj = 𝟙 _
    rw [← Category.assoc, comp_lift, comp_const, Category.comp_id, ← Category.id_comp (curry _),
      ← lift_whiskerLeft, Category.assoc, whiskerLeft_curry_ihom_ev_app]
    simp only [Functor.id_obj, lift_snd])

/-- `g` acts on an `n`-simplex `σ : Δⁿ → X` of `Sing X` by postcomposition, `σ ↦ g ∘ σ`.
Catalogue: ht-con-singular-complex-functor-on-g-equivariant-objects-and-naive. -/
theorem toSSetEquivariant_map_apply {G : Type u} [Group G] (X : SingleObj G ⥤ TopCat.{u}) (g : G)
    (n : SimplexCategoryᵒᵖ) (σ : (TopCat.toSSet.obj (X.obj (SingleObj.star G))).obj n) :
    TopCat.toSSetObjEquiv _ n ((((TopCat.toSSetEquivariant G).obj X).map
        (show SingleObj.star G ⟶ SingleObj.star G from g)).app n σ) =
      (X.map (show SingleObj.star G ⟶ SingleObj.star G from g)).hom.comp
        (TopCat.toSSetObjEquiv _ n σ) :=
  ContinuousMap.ext fun _ => rfl

/-- A space with trivial `G`-action goes to a simplicial set with trivial `G`-action.
Catalogue: ht-con-singular-complex-functor-on-g-equivariant-objects-and-naive. -/
theorem toSSetEquivariant_trivial {G : Type u} [Group G] (X : SingleObj G ⥤ TopCat.{u})
    (hX : ∀ g : G, X.map (show SingleObj.star G ⟶ SingleObj.star G from g) = 𝟙 _) (g : G) :
    ((TopCat.toSSetEquivariant G).obj X).map (show SingleObj.star G ⟶ SingleObj.star G from g) =
      𝟙 _ := by
  change TopCat.toSSet.map (X.map (show SingleObj.star G ⟶ SingleObj.star G from g)) = 𝟙 _
  rw [hX g, CategoryTheory.Functor.map_id]

end GSpaceBasicSanity

open CategoryTheory Limits Topology

namespace HT.Witnesses.Topology.Category.GSpace.Basic

/-- A finite discrete based `G`-set (a based `G`-space of `T_G` with finite discrete
underlying space). -/
structure FinBasedGSet (G : Type) [Group G] where
  /-- The underlying set. -/
  carrier : Type
  [finite : Finite carrier]
  [mulAction : MulAction G carrier]
  /-- The basepoint. -/
  base : carrier
  smul_base : ∀ g : G, g • base = base

attribute [instance] FinBasedGSet.finite FinBasedGSet.mulAction

namespace FinBasedGSet

variable {G : Type} [Group G]

/-- The discrete topology on the underlying set. -/
instance (X : FinBasedGSet G) : TopologicalSpace X.carrier := ⊥

instance (X : FinBasedGSet G) : DiscreteTopology X.carrier := ⟨rfl⟩

/-- A based map, not necessarily equivariant (a morphism of `T_G`). -/
@[ext]
structure BasedMap (X Y : FinBasedGSet G) where
  /-- The underlying map. -/
  toFun : X.carrier → Y.carrier
  map_base : toFun X.base = Y.base

/-- Finite discrete based `G`-sets and all based maps. -/
instance : Category (FinBasedGSet G) where
  Hom := BasedMap
  id X := ⟨id, rfl⟩
  comp f f' := ⟨f'.toFun ∘ f.toFun, by simp [f.map_base, f'.map_base]⟩

@[ext]
lemma hom_ext {X Y : FinBasedGSet G} {f f' : X ⟶ Y} (h : f.toFun = f'.toFun) : f = f' :=
  BasedMap.ext h

@[simp] lemma id_toFun (X : FinBasedGSet G) : (𝟙 X : X ⟶ X).toFun = id := rfl

@[simp] lemma comp_toFun {X Y Z : FinBasedGSet G} (f : X ⟶ Y) (f' : Y ⟶ Z) :
    (f ≫ f').toFun = f'.toFun ∘ f.toFun := rfl

/-- The zero morphism is the constant map at the basepoint. -/
instance : HasZeroMorphisms (FinBasedGSet G) where
  zero _ Y := ⟨⟨fun _ => Y.base, rfl⟩⟩
  comp_zero _ _ := rfl
  zero_comp _ {_ _} f := hom_ext (funext fun _ => f.map_base)

@[simp] lemma zero_toFun (X Y : FinBasedGSet G) :
    (0 : X ⟶ Y).toFun = fun _ => Y.base := rfl

/-- The conjugation action `(g • f)(x) = g • f(g⁻¹ • x)` on based maps. -/
instance (X Y : FinBasedGSet G) : MulAction G (X ⟶ Y) where
  smul g f := ⟨fun x => g • f.toFun (g⁻¹ • x), by
    simp only [X.smul_base, f.map_base, Y.smul_base]⟩
  one_smul f := hom_ext (funext fun x => by
    change (1 : G) • f.toFun ((1 : G)⁻¹ • x) = f.toFun x
    rw [inv_one, one_smul, one_smul])
  mul_smul g g' f := hom_ext (funext fun x => by
    change (g * g') • f.toFun ((g * g')⁻¹ • x) = g • g' • f.toFun (g'⁻¹ • g⁻¹ • x)
    rw [mul_inv_rev, mul_smul, mul_smul])

lemma smul_toFun {X Y : FinBasedGSet G} (g : G) (f : X ⟶ Y) (x : X.carrier) :
    (g • f).toFun x = g • f.toFun (g⁻¹ • x) := rfl

/-- The mapping space topology, induced from the pointwise topology on `X → Y` (equal to
the compact-open topology, `X` being finite discrete). -/
instance (X Y : FinBasedGSet G) : TopologicalSpace (X ⟶ Y) :=
  .induced (fun f : X ⟶ Y => f.toFun) Pi.topologicalSpace

/-- The mapping spaces are discrete (`X` finite, `Y` discrete). -/
instance (X Y : FinBasedGSet G) : DiscreteTopology (X ⟶ Y) :=
  Topology.IsEmbedding.discreteTopology
    ⟨Topology.IsInducing.induced (fun f : X ⟶ Y => f.toFun), fun _ _ h => hom_ext h⟩

/-- A discrete space is weak Hausdorff. -/
lemma weakHausdorffSpace_of_discrete (Z : Type) [TopologicalSpace Z] [DiscreteTopology Z] :
    WeakHausdorffSpace.{0} Z :=
  ⟨fun _ g => (isCompact_range g.continuous).isClosed⟩

/-- For a discrete group `G`, the finite discrete based `G`-sets with all based maps and the
conjugation action form a topological `G`-category: a full subcategory of `T_G`.
See more: Hill–Hopkins–Ravenel, On the nonexistence of elements of Kervaire invariant one, §2.1. -/
instance topologicalGCategory [TopologicalSpace G] [DiscreteTopology G] :
    TopologicalGCategory G (FinBasedGSet G) where
  continuousSMul _ _ := ⟨continuous_of_discreteTopology⟩
  compactlyGenerated _ _ := inferInstance
  weakHausdorff _ _ := weakHausdorffSpace_of_discrete _
  smul_zero g _ Y := hom_ext (funext fun _ => Y.smul_base g)
  smul_id g X := hom_ext (funext fun x => smul_inv_smul g x)
  smul_comp g X Y Z f f' := hom_ext (funext fun x => by
    simp only [comp_toFun, Function.comp_apply, smul_toFun, inv_smul_smul])
  continuous_comp X Y Z :=
    @continuous_from_compactlyGenerated _ _ (TopCat.of ((X ⟶ Y) × (Y ⟶ Z))).str _ _ fun _ k =>
      (continuous_of_discreteTopology (α := (X ⟶ Y) × (Y ⟶ Z))).comp k.2

end FinBasedGSet

/-- The cyclic group `C₂ = Multiplicative (ZMod 2)`, discrete. -/
abbrev C2 : Type := Multiplicative (ZMod 2)

/-- Decidable equality on `C₂`. -/
instance : DecidableEq C2 := inferInstanceAs (DecidableEq (ZMod 2))

/-- `T_{C₂}` on finite discrete based `C₂`-sets: based maps, conjugation action, discrete mapping
spaces — a topological `C₂`-category.
See more: Hill–Hopkins–Ravenel, On the nonexistence of elements of Kervaire invariant one, §2.1,
unnumbered (the example `T_G`, restricted to finite discrete `G`-spaces).
Catalogue: ht-def-topological-g-category. -/
theorem tgcC2 : TopologicalGCategory C2 (FinBasedGSet C2) :=
  inferInstance

/-- `C₂₊ = {∗} ⊔ C₂`, the free based `C₂`-set, based at `none`. -/
def freeC2 : FinBasedGSet C2 where
  carrier := Option C2
  mulAction :=
    { smul := fun g => Option.map (g * ·)
      one_smul := fun x => by
        change Option.map _ x = x
        cases x <;> simp
      mul_smul := fun g g' x => by
        change Option.map _ x = Option.map _ (Option.map _ x)
        cases x <;> simp [mul_assoc] }
  base := none
  smul_base _ := rfl

/-- Non-degeneracy: the conjugation action on `T_{C₂}(C₂₊, C₂₊)` is non-trivial: the based map
sending `1 ↦ 1` and the generator to the basepoint is moved by the generator.
Catalogue: ht-def-topological-g-category. -/
theorem exists_smul_ne_finBasedC2 : ∃ (g : C2) (f : freeC2 ⟶ freeC2), g • f ≠ f := by
  let f : freeC2 ⟶ freeC2 :=
    ⟨fun x => x.bind fun a => if a = 1 then some 1 else none, rfl⟩
  refine ⟨Multiplicative.ofAdd 1, f, fun h => ?_⟩
  have h1 := congrArg (fun φ : freeC2 ⟶ freeC2 => φ.toFun (some 1)) h
  change Option.map (Multiplicative.ofAdd 1 * ·)
      ((Option.map ((Multiplicative.ofAdd (1 : ZMod 2))⁻¹ * ·) (some 1)).bind
        fun a : C2 => if a = 1 then some 1 else none) = (some 1 : Option C2) at h1
  revert h1
  decide

/-- The trivial subgroup of `C₂`, closed (the topology is discrete). -/
def botC2 : ClosedSubgroup C2 := ⟨⊥, isClosed_discrete _⟩

/-- `(C₂)₊ = (C₂/e × ∗) ⊔ ∗`, the free `C₂`-orbit with a disjoint fixed basepoint. -/
noncomputable def freeOrbitPlusBased : ContAction.Based C2 :=
  ContAction.addBasepoint.obj (ContAction.orbit C2 botC2)

/-- The underlying space of `(C₂)₊` is discrete. -/
instance : DiscreteTopology freeOrbitPlusBased.right.obj.V :=
  inferInstanceAs (DiscreteTopology (((C2 ⧸ (⊥ : Subgroup C2)) × PUnit.{1}) ⊕ PUnit.{1}))

/-- `(C₂)₊ = C₂/e₊`, the free `C₂`-orbit with a disjoint fixed basepoint, as an object of HHR's
`T_{C₂}`: its underlying space is discrete, hence compactly generated and weak Hausdorff.
See more: Hill–Hopkins–Ravenel, On the nonexistence of elements of Kervaire invariant one, §2.1,
unnumbered (the objects of `T_G`; orbits `G/H₊` are the basic cells).
Catalogue: ht-def-topological-g-category. -/
noncomputable def freeOrbitPlusArrows : PointedGSpace.Arrows C2 where
  obj := ⟨freeOrbitPlusBased, inferInstance, FinBasedGSet.weakHausdorffSpace_of_discrete _⟩

/-- Non-degeneracy: in `(C₂)₊` the generator moves the point `[e]` of the free orbit.
Catalogue: ht-def-topological-g-category. -/
theorem freeOrbitPlusArrows_act_ne :
    ContAction.Based.act freeOrbitPlusArrows.obj.obj (Multiplicative.ofAdd 1)
      (Sum.inl ((QuotientGroup.mk 1 : C2 ⧸ (⊥ : Subgroup C2)), PUnit.unit)) ≠
      Sum.inl ((QuotientGroup.mk 1 : C2 ⧸ (⊥ : Subgroup C2)), PUnit.unit) := by
  intro h
  have h1 := congrArg (fun z => Sum.elim (fun q => q.1) (fun _ => QuotientGroup.mk 1) z) h
  simp only at h1
  change (QuotientGroup.mk (Multiplicative.ofAdd (1 : ZMod 2) * 1) : C2 ⧸ (⊥ : Subgroup C2)) =
    QuotientGroup.mk 1 at h1
  rw [QuotientGroup.eq] at h1
  simp at h1

/-- The basepoint of `(C₂)₊` is not the point `[e]`: the object is not a point.
Catalogue: ht-def-topological-g-category. -/
theorem freeOrbitPlusArrows_pt_ne :
    ContAction.Based.pt freeOrbitPlusArrows.obj.obj ≠
      Sum.inl ((QuotientGroup.mk 1 : C2 ⧸ (⊥ : Subgroup C2)), PUnit.unit) :=
  Sum.inr_ne_inl

end HT.Witnesses.Topology.Category.GSpace.Basic
