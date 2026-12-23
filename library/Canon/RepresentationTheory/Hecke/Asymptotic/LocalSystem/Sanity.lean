import Canon.RepresentationTheory.Hecke.Asymptotic.LocalSystem
import Mathlib.CategoryTheory.Filtered.Connected
import Mathlib.CategoryTheory.Limits.Connected
import Mathlib.CategoryTheory.Sites.CoverLifting
import Mathlib.Geometry.RingedSpace.Stalks
import Mathlib.Topology.Sheaves.Sheafify
import Mathlib.Data.Complex.Basic
import Mathlib.Topology.Instances.Int

universe u v

open CategoryTheory TopologicalSpace Opposite Topology

namespace SemidirectProduct

/-- The `G`-conjugacy class of the identity of `G̃` is `{1}` (catches a class formed by left
translates `inl g * x`, which would be all of `G`).
Catalogue: rt-con-dual-group-g-set-equivariant-local-systems-conjugacy-classes. -/
theorem leftConjClass_one {G A : Type u} [Group G] [Group A] (φ : A →* MulAut G) :
    leftConjClass φ 1 = {1} := by
  ext y
  simp only [leftConjClass, Set.mem_range, mul_one, mul_inv_cancel, exists_const,
    Set.mem_singleton_iff]
  exact eq_comm

/-- For trivial `G` every `G`-conjugacy class of `G̃ = 1 ⋊ A` is a single point (catches the
`G̃`-conjugacy class, which for trivial `G` is the conjugacy class in `A`).
Catalogue: rt-con-dual-group-g-set-equivariant-local-systems-conjugacy-classes. -/
theorem leftConjClass_of_subsingleton {G A : Type u} [Group G] [Subsingleton G] [Group A]
    (φ : A →* MulAut G) (x : G ⋊[φ] A) : leftConjClass φ x = {x} := by
  ext y
  simp only [leftConjClass, Set.mem_range, Set.mem_singleton_iff]
  constructor
  · rintro ⟨g, rfl⟩
    rw [Subsingleton.elim g 1, map_one, one_mul, inv_one, mul_one]
  · rintro rfl
    exact ⟨1, by rw [map_one, one_mul, inv_one, mul_one]⟩

/-- Inversion on `ℤ`, written multiplicatively: the nontrivial automorphism. -/
abbrev intInv : MulAut (Multiplicative ℤ) := MulEquiv.inv (Multiplicative ℤ)

/-- Twisted conjugacy: for `G = ℤ` (multiplicatively) and `A = Aut(ℤ)` acting tautologically,
the `G`-class of `(0, σ)`, `σ` the inversion, is `{(2m, σ)}`: it contains `(2, σ)` and not
`(1, σ)` (catches a class that ignores the twist `φ`, which would be `{(0, σ)}`, and one formed
by translates, which would contain `(1, σ)`).
Catalogue: rt-con-dual-group-g-set-equivariant-local-systems-conjugacy-classes. -/
theorem leftConjClass_intInv :
    (⟨Multiplicative.ofAdd 2, intInv⟩ : Multiplicative ℤ ⋊[MonoidHom.id _] MulAut _) ∈
        leftConjClass (MonoidHom.id _) ⟨1, intInv⟩ ∧
      (⟨Multiplicative.ofAdd 1, intInv⟩ : Multiplicative ℤ ⋊[MonoidHom.id _] MulAut _) ∉
        leftConjClass (MonoidHom.id _) ⟨1, intInv⟩ := by
  constructor
  · refine ⟨Multiplicative.ofAdd 1, ?_⟩
    ext
    · simp only [mul_left, inv_left, left_inl, right_inl, mul_right, MonoidHom.id_apply,
        map_one, inv_one, MulAut.one_apply, mul_one]
      rfl
    · simp
  · rintro ⟨g, hg⟩
    have h := congrArg (fun y => Multiplicative.toAdd y.left) hg
    change Multiplicative.toAdd g + 0 + -(-Multiplicative.toAdd g) = 1 at h
    omega

/-- The twisted `G`-conjugacy class of `(0, σ)` in `G̃ = ℤ ⋊ Aut(ℤ)` (`ℤ` written
multiplicatively, `σ` the inversion): the class `{(2m, σ)}` of `leftConjClass_intInv`, a
conjugacy class of `G̃` in the non-identity component `G σ` (Lusztig §26.1, p. 123). -/
def twistedIntClass : LeftConjClass (MonoidHom.id (MulAut (Multiplicative ℤ))) :=
  ⟨leftConjClass _ ⟨1, intInv⟩, _, rfl⟩

end SemidirectProduct

namespace TopCat.EquivariantLocalSystem

variable {k : Type u} [Field k] {G : Type v} [Group G] [TopologicalSpace G] {X : TopCat.{u}}
  [MulAction G X] (E : EquivariantLocalSystem k G X)

/-- `g⁻¹` undoes `g` on stalks: `E_x → E_{g x} → E_{g⁻¹ g x} = E_x` is the identity (catches an
action without the unit law, e.g. a projective action).
Catalogue: rt-con-dual-group-g-set-equivariant-local-systems-conjugacy-classes. -/
theorem stalkMap_inv_stalkMap (g : G) (x : X) (v : E.sheaf.presheaf.stalk x) :
    (⟨g⁻¹ • g • x, E.stalkMap g⁻¹ (g • x) (E.stalkMap g x v)⟩ :
      Σ y : X, E.sheaf.presheaf.stalk y) = ⟨x, v⟩ := by
  rw [← E.stalkMap_mul, inv_mul_cancel]
  exact E.stalkMap_one x v

/-- The stalk maps of an equivariant local system are injective. -/
theorem stalkMap_injective (g : G) (x : X) : Function.Injective (E.stalkMap g x) := by
  intro v w h
  have hv := E.stalkMap_inv_stalkMap g x v
  have hw := E.stalkMap_inv_stalkMap g x w
  rw [h] at hv
  exact eq_of_heq (Sigma.mk.inj_iff.mp (hv.symm.trans hw)).2

/-- An equivariant sub-local-system has the same rank at `x` and at `g x` (catches a
sub-object notion without `G`-stability, i.e. plain sub-local-systems, whose rank need not be
constant along orbits).
Catalogue: rt-con-dual-group-g-set-equivariant-local-systems-conjugacy-classes. -/
theorem IsSubLocalSystem.finrank_smul {E : EquivariantLocalSystem k G X}
    {W : ∀ x : X, Submodule k (E.sheaf.presheaf.stalk x)} (hW : E.IsSubLocalSystem W) (g : G)
    (x : X) : Module.finrank k (W (g • x)) = Module.finrank k (W x) := by
  have key : ∀ (h : G) (y : X), Module.finrank k (W y) ≤ Module.finrank k (W (h • y)) := by
    intro h y
    have := E.finiteDimensional_stalk (h • y)
    let f : W y →ₗ[k] W (h • y) :=
      LinearMap.codRestrict (W (h • y)) ((E.stalkMap h y).comp (W y).subtype)
        (fun v => hW.smul_mem h y v v.2)
    exact LinearMap.finrank_le_finrank_of_injective (f := f)
      (fun a b hab => Subtype.ext (E.stalkMap_injective h y (congrArg Subtype.val hab)))
  refine le_antisymm ?_ (key g x)
  have := key g⁻¹ (g • x)
  rwa [inv_smul_smul] at this

/-- The zero family is an equivariant sub-local-system (catches a sub-object notion that
forces the rank of `E`, allowing only `E` itself).
Catalogue: rt-con-dual-group-g-set-equivariant-local-systems-conjugacy-classes. -/
theorem isSubLocalSystem_bot : E.IsSubLocalSystem fun _ => ⊥ where
  smul_mem g x v hv := by
    rw [Submodule.mem_bot] at hv ⊢
    rw [hv, map_zero]
  exists_section x v hv := by
    rw [Submodule.mem_bot] at hv
    refine ⟨⊤, Opens.mem_top x, 0, by rw [map_zero, hv], fun y hy => ?_⟩
    rw [map_zero]
    exact Submodule.zero_mem _
  finrank_eventually x := Filter.Eventually.of_forall fun y => by simp

/-- On the empty space there is no irreducible equivariant local system (catches an
irreducibility predicate without the nonzero clause, under which the zero local system is
irreducible).
Catalogue: rt-con-dual-group-g-set-equivariant-local-systems-conjugacy-classes. -/
theorem not_isIrreducible_of_isEmpty [IsEmpty X] : ¬ E.IsIrreducible := fun h => by
  obtain ⟨x, -⟩ := h.1
  exact isEmptyElim x

end TopCat.EquivariantLocalSystem

namespace SemidirectProduct

open TopCat

/-- Two pairs `(C, E)`, `(C, E')` equal in `𝒥` have stalks `E_x ≅ E'_x` intertwining the
actions of `G` (catches identifying `E` and `E'` when only their underlying local systems are
isomorphic, or not at all).
Catalogue: rt-con-dual-group-g-set-equivariant-local-systems-conjugacy-classes. -/
theorem LusztigSet.exists_stalkEquiv_of_eq {k : Type u} [Field k] {G A : Type u} [Group G]
    [TopologicalSpace G] [Group A] {φ : A →* MulAut G} {C : LeftConjClass φ}
    {E E' : {E : EquivariantLocalSystem k G C.space // E.IsIrreducible}}
    (h : (⟨C, Quot.mk _ E⟩ : LusztigSet k φ) = ⟨C, Quot.mk _ E'⟩) :
    ∃ e : ∀ x, E.1.sheaf.presheaf.stalk x ≃ₗ[k] E'.1.sheaf.presheaf.stalk x,
      ∀ (g : G) (x : C.space) (v : E.1.sheaf.presheaf.stalk x),
        e (g • x) (E.1.stalkMap g x v) = E'.1.stalkMap g x (e x v) := by
  have hE := Quot.eqvGen_exact (eq_of_heq (Sigma.mk.inj_iff.mp h).2)
  clear h
  induction hE with
  | rel a b hab =>
    obtain ⟨i⟩ := hab
    exact ⟨fun x => ((Presheaf.stalkFunctor _ x).mapIso
      ((sheafToPresheaf _ _).mapIso i.iso)).toLinearEquiv, i.stalkMap_comm⟩
  | refl a => exact ⟨fun x => LinearEquiv.refl k _, fun _ _ _ => rfl⟩
  | symm a b _ ih =>
    obtain ⟨e, he⟩ := ih
    refine ⟨fun x => (e x).symm, fun g x v => (e (g • x)).injective ?_⟩
    simp only [LinearEquiv.apply_symm_apply, he]
  | trans a b c _ _ ih₁ ih₂ =>
    obtain ⟨e₁, he₁⟩ := ih₁
    obtain ⟨e₂, he₂⟩ := ih₂
    exact ⟨fun x => (e₁ x).trans (e₂ x), fun g x v => by
      simp only [LinearEquiv.trans_apply, he₁, he₂]⟩

end SemidirectProduct

noncomputable section

open Limits

namespace SemidirectProduct

section ConstantSheaf

variable {k : Type u} [Field k]

attribute [local instance] IsFiltered.isConnected in
/-- The stalk of the constant sheaf with value `V` is `V`. -/
private def constantSheafStalkIso (Y : TopCat.{u}) (V : ModuleCat.{u} k) (y : Y) :
    TopCat.Presheaf.stalk (X := Y)
      ((constantSheaf (Opens.grothendieckTopology Y) (ModuleCat.{u} k)).obj V).obj y ≅ V := by
  let P : Y.Presheaf (ModuleCat.{u} k) := (Functor.const _).obj V
  have := TopCat.Presheaf.stalkFunctor_map_unit_toSheafify_isIso y (ModuleCat.{u} k) P
  exact (asIso ((TopCat.Presheaf.stalkFunctor (ModuleCat.{u} k) y).map
    (toSheafify (Opens.grothendieckTopology Y) P))).symm ≪≫
      colimit.isoColimitCocone ⟨constCocone _ V, isColimitConstCocone _ V⟩

/-- The restriction of a constant sheaf to an open `U` is constant. -/
private theorem isConstant_sheafRestrict_constantSheaf {X : TopCat.{u}} (U : Opens X)
    (V : ModuleCat.{u} k) :
    (U.sheafRestrict.obj ((constantSheaf (Opens.grothendieckTopology X)
      (ModuleCat.{u} k)).obj V)).IsConstant (Opens.grothendieckTopology U) := by
  have H : Topology.IsOpenEmbedding
      (TopCat.Hom.hom (TopCat.ofHom (X := TopCat.of U) ⟨_, continuous_subtype_val⟩)) :=
    U.isOpenEmbedding
  have := H.functor_isContinuous
  have : H.isOpenMap.functor.IsCocontinuous (Opens.grothendieckTopology U)
      (Opens.grothendieckTopology X) := by
    rw [H.isOpenMap.adjunction.isCocontinuous_iff_coverPreserving]
    exact coverPreserving_opens_map (X := TopCat.of U) (Y := X)
      (TopCat.ofHom ⟨_, continuous_subtype_val⟩)
  exact Sheaf.isConstant_of_iso _
    ((H.isOpenMap.functor.pushforwardContinuousSheafificationCompatibility (ModuleCat.{u} k)
      (Opens.grothendieckTopology U) (Opens.grothendieckTopology X)).app
        ((Functor.const _).obj V)).symm

/-- The constant local system on `X` with finite-dimensional value `V`. -/
private def constantLocalSystem (X : TopCat.{u}) (V : ModuleCat.{u} k) [FiniteDimensional k V] :
    TopCat.LocalSystem k X :=
  ⟨⟨_, fun _ => ⟨⊤, _root_.trivial, isConstant_sheafRestrict_constantSheaf ⊤ V⟩⟩,
    fun x => Module.Finite.equiv (constantSheafStalkIso X V x).toLinearEquiv.symm⟩

end ConstantSheaf

section Trivial

variable {k : Type u} [Field k] {G : Type v} [Group G] [TopologicalSpace G] {X : TopCat.{u}}
  [MulAction G X]

/-- Specialization maps between stalks at equal points agree in the total space. -/
private theorem sigma_stalkSpecializes_eq (F : X.Presheaf (ModuleCat.{u} k)) {x y y' : X}
    (e : y = y') (h : y ⤳ x) (h' : y' ⤳ x) (v : F.stalk x) :
    (⟨y, (F.stalkSpecializes h).hom v⟩ : Σ z : X, F.stalk z) =
      ⟨y', (F.stalkSpecializes h').hom v⟩ := by
  subst e; rfl

/-- A local system on a `G`-space in which every `g x` specializes to `x` (e.g. `G` acts
trivially), with `G` acting on stalks by the specialization maps. -/
private def ofSpecializes (L : TopCat.LocalSystem k X) (h : ∀ (g : G) (x : X), (g • x) ⤳ x) :
    TopCat.EquivariantLocalSystem k G X where
  toLocalSystem := L
  stalkMap g x := (L.sheaf.presheaf.stalkSpecializes (h g x)).hom
  stalkMap_one x v := by
    rw [sigma_stalkSpecializes_eq _ (one_smul G x) _ (specializes_refl x),
      TopCat.Presheaf.stalkSpecializes_refl]
    rfl
  stalkMap_mul g g' x v := by
    rw [← ModuleCat.comp_apply, TopCat.Presheaf.stalkSpecializes_comp]
    exact sigma_stalkSpecializes_eq _ (mul_smul g g' x) _ _ v
  locallyInduced U s g₀ x₀ hx₀ :=
    ⟨U, s, Set.univ ×ˢ (U : Set X), prod_mem_nhds Filter.univ_mem (U.isOpen.mem_nhds hx₀),
      fun p hp => ⟨hp.2, (h p.1 p.2).mem_open U.isOpen hp.2, by
        rw [← ModuleCat.comp_apply, TopCat.Presheaf.germ_stalkSpecializes]⟩⟩

/-- The stalk maps of the identity isomorphism commute with the action. -/
private theorem isoRefl_stalkMap_comm (E : TopCat.EquivariantLocalSystem k G X) (g : G) (x : X)
    (v : E.sheaf.presheaf.stalk x) :
    ((TopCat.Presheaf.stalkFunctor _ (g • x)).map
        ((sheafToPresheaf _ _).map (Iso.refl E.sheaf).hom)).hom (E.stalkMap g x v) =
      E.stalkMap g x
        (((TopCat.Presheaf.stalkFunctor _ x).map ((sheafToPresheaf _ _).map
          (Iso.refl E.sheaf).hom)).hom v) := by
  erw [Iso.refl_hom, CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id]
  rfl

end Trivial

section Discrete

variable {k : Type u} [Field k] {G : Type v} [Group G] [TopologicalSpace G] {X : TopCat.{u}}
  [MulAction G X]

/-- An equivariant local system with rank-one stalks on a single `G`-orbit is irreducible. -/
private theorem isIrreducible_of_finrank_eq_one (E : TopCat.EquivariantLocalSystem k G X)
    (x₀ : X) (htrans : ∀ x : X, ∃ g : G, g • x₀ = x)
    (h : ∀ x : X, Module.finrank k (E.sheaf.presheaf.stalk x) = 1) : E.IsIrreducible := by
  refine ⟨⟨x₀, Module.nontrivial_of_finrank_eq_succ (h x₀)⟩, fun W hW => ?_⟩
  have hrank : ∀ x, Module.finrank k (W x) = Module.finrank k (W x₀) := fun x => by
    obtain ⟨g, rfl⟩ := htrans x
    exact hW.finrank_smul g x₀
  have hle : Module.finrank k (W x₀) ≤ 1 := by
    have := E.finiteDimensional_stalk x₀
    exact h x₀ ▸ Submodule.finrank_le (W x₀)
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle with h0 | h1
  · refine Or.inl fun x => ?_
    have := E.finiteDimensional_stalk x
    exact Submodule.finrank_eq_zero.mp ((hrank x).trans h0)
  · refine Or.inr fun x => ?_
    have := E.finiteDimensional_stalk x
    exact Submodule.eq_top_of_finrank_eq (((hrank x).trans h1).trans (h x).symm)

/-- On a discrete space every `G`-stable family of subspaces of the stalks is an equivariant
sub-local-system. -/
private theorem isSubLocalSystem_of_discrete [DiscreteTopology X]
    (E : TopCat.EquivariantLocalSystem k G X)
    (W : ∀ x : X, Submodule k (E.sheaf.presheaf.stalk x))
    (hW : ∀ (g : G) (x : X) (v : E.sheaf.presheaf.stalk x), v ∈ W x →
      E.stalkMap g x v ∈ W (g • x)) :
    E.IsSubLocalSystem W where
  smul_mem := hW
  exists_section x v hv := by
    obtain ⟨U, hx, s, hs⟩ := TopCat.Presheaf.exists_germ_eq _ v
    have hle : (⟨{x}, isOpen_discrete _⟩ : Opens X) ≤ U := Set.singleton_subset_iff.mpr hx
    refine ⟨⟨{x}, isOpen_discrete _⟩, Set.mem_singleton x,
      E.sheaf.presheaf.map (homOfLE hle).op s, ?_, ?_⟩
    · exact (TopCat.Presheaf.germ_res_apply _ (homOfLE hle) x (Set.mem_singleton x) s).trans hs
    · rintro y rfl
      convert hv using 1
      exact (TopCat.Presheaf.germ_res_apply _ (homOfLE hle) _ (Set.mem_singleton _) s).trans hs
  finrank_eventually x := Filter.eventually_of_mem ((isOpen_discrete {x}).mem_nhds rfl)
    fun y hy => by rw [Set.mem_singleton_iff.mp hy]

/-- Multiplication by a scalar `c` as an endomorphism of a sheaf of `k`-modules. -/
private def sheafSmulHom (F : TopCat.Sheaf (ModuleCat.{u} k) X) (c : k) : F ⟶ F :=
  ObjectProperty.homMk
    { app := fun _ => ModuleCat.ofHom (c • LinearMap.id)
      naturality := fun _ _ f => by ext v; simp }

/-- The stalk maps of `sheafSmulHom F c` are multiplication by `c`. -/
private theorem stalk_sheafSmulHom (F : TopCat.Sheaf (ModuleCat.{u} k) X) (c : k) (x : X)
    (v : F.presheaf.stalk x) :
    ((TopCat.Presheaf.stalkFunctor _ x).map ((sheafToPresheaf _ _).map
      (sheafSmulHom F c))).hom v = c • v := by
  obtain ⟨U, hx, s, rfl⟩ := TopCat.Presheaf.exists_germ_eq _ v
  erw [TopCat.Presheaf.stalkFunctor_map_germ_apply]
  exact map_smul _ c s

/-- Multiplication by a unit `c` as an automorphism of an equivariant local system. -/
private def smulIso (E : TopCat.EquivariantLocalSystem k G X) (c : kˣ) : E.Iso E where
  iso :=
    { hom := sheafSmulHom E.sheaf (c : k)
      inv := sheafSmulHom E.sheaf ((c⁻¹ : kˣ) : k)
      hom_inv_id := by
        apply Sheaf.hom_ext; ext U v
        change ((c⁻¹ : kˣ) : k) • (c : k) • v = v
        rw [smul_smul, Units.inv_mul, one_smul]
      inv_hom_id := by
        apply Sheaf.hom_ext; ext U v
        change (c : k) • ((c⁻¹ : kˣ) : k) • v = v
        rw [smul_smul, Units.mul_inv, one_smul] }
  stalkMap_comm g x v := by
    rw [stalk_sheafSmulHom, stalk_sheafSmulHom, map_smul]

variable (V : ModuleCat.{u} k)

private theorem stalkIso_hom_inv_apply (x : X) (w : V) :
    (constantSheafStalkIso X V x).hom.hom ((constantSheafStalkIso X V x).inv.hom w) = w :=
  (constantSheafStalkIso X V x).toLinearEquiv.apply_symm_apply w

private theorem stalkIso_inv_hom_apply [FiniteDimensional k V] (x : X)
    (v : (constantLocalSystem X V).sheaf.presheaf.stalk x) :
    (constantSheafStalkIso X V x).inv.hom ((constantSheafStalkIso X V x).hom.hom v) = v :=
  (constantSheafStalkIso X V x).toLinearEquiv.symm_apply_apply v

/-- The identifications `V ≅ E_y` of the constant local system agree along `y = y'` in the
total space. -/
private theorem sigma_stalkIso_inv_eq [FiniteDimensional k V] {y y' : X} (e : y = y') (w : V) :
    (⟨y, (constantSheafStalkIso X V y).inv.hom w⟩ :
      Σ z : X, (constantLocalSystem X V).sheaf.presheaf.stalk z) =
      ⟨y', (constantSheafStalkIso X V y').inv.hom w⟩ := by
  subst e; rfl

/-- The stalk maps `E_x ≅ V → V ≅ E_{g x}` of `ρ g` on the constant local system `V`. -/
private def repStalkMap [FiniteDimensional k V] (ρ : Representation k G V) (g : G) (x : X) :
    (constantLocalSystem X V).sheaf.presheaf.stalk x →ₗ[k]
      (constantLocalSystem X V).sheaf.presheaf.stalk (g • x) :=
  (constantSheafStalkIso X V (g • x)).inv.hom ∘ₗ ρ g ∘ₗ (constantSheafStalkIso X V x).hom.hom

/-- The constant local system `V` on a discrete `G`-space, `G` discrete, with `G` acting on
every stalk `V` through the representation `ρ` (and moving the points). -/
private def ofRep [DiscreteTopology G] [DiscreteTopology X] [FiniteDimensional k V]
    (ρ : Representation k G V) : TopCat.EquivariantLocalSystem k G X where
  toLocalSystem := constantLocalSystem X V
  stalkMap := repStalkMap V ρ
  stalkMap_one x v := by
    change (⟨(1 : G) • x, (constantSheafStalkIso X V ((1 : G) • x)).inv.hom
      (ρ 1 ((constantSheafStalkIso X V x).hom.hom v))⟩ :
        Σ y : X, (constantLocalSystem X V).sheaf.presheaf.stalk y) = _
    rw [map_one, Module.End.one_apply, sigma_stalkIso_inv_eq V (one_smul G x),
      stalkIso_inv_hom_apply]
  stalkMap_mul g h x v := by
    change (⟨(g * h) • x, (constantSheafStalkIso X V ((g * h) • x)).inv.hom
      (ρ (g * h) ((constantSheafStalkIso X V x).hom.hom v))⟩ :
        Σ y : X, (constantLocalSystem X V).sheaf.presheaf.stalk y) =
      ⟨g • h • x, (constantSheafStalkIso X V (g • h • x)).inv.hom (ρ g
        ((constantSheafStalkIso X V (h • x)).hom.hom ((constantSheafStalkIso X V (h • x)).inv.hom
          (ρ h ((constantSheafStalkIso X V x).hom.hom v)))))⟩
    rw [stalkIso_hom_inv_apply, map_mul, Module.End.mul_apply]
    exact sigma_stalkIso_inv_eq V (mul_smul g h x) _
  locallyInduced U s g₀ x₀ hx₀ := by
    obtain ⟨V', hV', t, ht⟩ := TopCat.Presheaf.exists_germ_eq _
      (repStalkMap V ρ g₀ x₀ (((constantLocalSystem X V).sheaf.presheaf.germ U x₀ hx₀).hom s))
    refine ⟨V', t, {(g₀, x₀)}, (isOpen_discrete _).mem_nhds rfl, ?_⟩
    rintro p rfl
    exact ⟨hx₀, hV', ht.symm⟩

private theorem ofRep_stalkMap [DiscreteTopology G] [DiscreteTopology X] [FiniteDimensional k V]
    (ρ : Representation k G V) (g : G) (x : X) :
    (ofRep (X := X) V ρ).stalkMap g x = repStalkMap V ρ g x := rfl

/-- `G` acting on `V` by scalars through a character `χ`. -/
private def charRep (χ : G →* k) : Representation k G V where
  toFun g := χ g • LinearMap.id
  map_one' := LinearMap.ext fun v => by simp
  map_mul' g h := LinearMap.ext fun v => by
    change χ (g * h) • v = χ g • χ h • v
    rw [map_mul, mul_smul]

end Discrete

/-- `G` acting on `k²` diagonally, trivially on `e₀` and through a character `χ` on `e₁`. -/
private def diagRep {k : Type u} [Field k] {G : Type v} [Group G] (χ : G →* k) :
    Representation k G (Fin 2 → k) where
  toFun g := LinearMap.pi fun i => (![1, χ g] i) • LinearMap.proj i
  map_one' := LinearMap.ext fun v => funext fun i => by fin_cases i <;> simp
  map_mul' g h := LinearMap.ext fun v => funext fun i => by fin_cases i <;> simp [mul_smul]

/-- A `G`-conjugacy class of `G̃ = G ⋊ A` is discrete when `G` is. -/
instance LeftConjClass.discreteTopology_space {G A : Type u} [Group G] [Group A]
    [TopologicalSpace G] [DiscreteTopology G] {φ : A →* MulAut G} (C : LeftConjClass φ) :
    @DiscreteTopology C.space C.space.str := by
  let : TopologicalSpace A := ⊥
  have : DiscreteTopology A := ⟨rfl⟩
  exact @DiscreteTopology.of_continuous_injective C.space (G × A) C.space.str _ _
    (fun c => ((c : C.carrier).1.left, (c : C.carrier).1.right)) continuous_induced_dom
    fun c d h => Subtype.ext (SemidirectProduct.ext (congrArg Prod.fst h) (congrArg Prod.snd h))

section Model

/-- `φ : Aut(ℤ) → Aut(ℤ)` the tautological action, `ℤ` written multiplicatively. -/
abbrev autInt : MulAut (Multiplicative ℤ) →* MulAut (Multiplicative ℤ) := MonoidHom.id _

/-- The `G`-conjugacy class `{1}` of `G̃ = ℤ ⋊ Aut(ℤ)`. -/
def unitClass : LeftConjClass autInt := ⟨leftConjClass autInt 1, 1, rfl⟩

theorem unitClass_eq_one (c : unitClass.space) : (c : unitClass.carrier).1 = 1 := by
  obtain ⟨g, hg⟩ := (c : unitClass.carrier).2
  rw [← hg]
  change inl g * 1 * (inl g)⁻¹ = 1
  rw [mul_one, mul_inv_cancel]

instance : Subsingleton unitClass.space :=
  ⟨fun c d => Subtype.ext ((unitClass_eq_one c).trans (unitClass_eq_one d).symm)⟩

theorem unitClass_smul (g : Multiplicative ℤ) (c : unitClass.space) : g • c = c :=
  Subsingleton.elim _ _

/-- The trivial rank-one `ℂ`-local system on the class `{1}` of `ℤ ⋊ Aut(ℤ)`, with `G = ℤ`
acting trivially: the constant local system `ℂ` on `unitClass.space`, made equivariant since
every `g` fixes the point. This is the pair `({1}, ℂ)` of Lusztig's `𝒥` (§26.1, p. 123). -/
def trivialOnUnit :
    TopCat.EquivariantLocalSystem ℂ (Multiplicative ℤ) unitClass.space :=
  ofSpecializes (constantLocalSystem unitClass.space (ModuleCat.of ℂ ℂ))
    fun g c => by rw [unitClass_smul]; exact @specializes_refl _ unitClass.space.str c

/-- The whole of `trivialOnUnit` is an equivariant sub-local-system of itself. -/
theorem trivialOnUnit_isSub_top :
    trivialOnUnit.IsSubLocalSystem fun _ => ⊤ where
  smul_mem _ _ _ _ := Submodule.mem_top
  exists_section x v _ := by
    obtain ⟨U, hx, s, hs⟩ := TopCat.Presheaf.exists_germ_eq _ v
    exact ⟨U, hx, s, hs, fun _ _ => Submodule.mem_top⟩
  finrank_eventually x := Filter.Eventually.of_forall fun y => by rw [Subsingleton.elim y x]

/-- The identity isomorphism of `trivialOnUnit`. -/
def trivialOnUnitIsoRefl : trivialOnUnit.Iso trivialOnUnit where
  iso := Iso.refl _
  stalkMap_comm g x v := isoRefl_stalkMap_comm trivialOnUnit g x v

/-- The constant rank-two `ℂ`-local system `ℂ²` on the class `{1}` of `ℤ ⋊ Aut(ℤ)`, `G = ℤ`
acting trivially on stalks. -/
def planeOnUnit :
    TopCat.EquivariantLocalSystem ℂ (Multiplicative ℤ) unitClass.space :=
  ofSpecializes (constantLocalSystem unitClass.space (ModuleCat.of ℂ (Fin 2 → ℂ)))
    fun g c => by rw [unitClass_smul]; exact @specializes_refl _ unitClass.space.str c

/-- The identification `ℂ² ≅ E_x` of the stalks of `planeOnUnit`. -/
def planeStalkInv (x : unitClass.space) :
    (Fin 2 → ℂ) →ₗ[ℂ] planeOnUnit.sheaf.presheaf.stalk x :=
  (constantSheafStalkIso unitClass.space (ModuleCat.of ℂ (Fin 2 → ℂ)) x).inv.hom

private theorem planeStalkInv_injective (x : unitClass.space) :
    Function.Injective (planeStalkInv x) :=
  (constantSheafStalkIso unitClass.space (ModuleCat.of ℂ (Fin 2 → ℂ)) x).toLinearEquiv.symm
    |>.injective

/-- The line `ℂ · e₀ ⊆ ℂ²`, transported to each stalk of `planeOnUnit`. -/
def lineOnUnit (x : unitClass.space) : Submodule ℂ (planeOnUnit.sheaf.presheaf.stalk x) :=
  (Submodule.span ℂ {(Pi.single 0 1 : Fin 2 → ℂ)}).map (planeStalkInv x)

/-- The line is a nonzero subspace of each stalk. -/
theorem lineOnUnit_ne_bot (x : unitClass.space) : lineOnUnit x ≠ ⊥ := by
  intro h
  have hmem : planeStalkInv x (Pi.single 0 1) ∈ lineOnUnit x :=
    Submodule.mem_map_of_mem (Submodule.mem_span_singleton_self _)
  rw [h, Submodule.mem_bot] at hmem
  have h0 := planeStalkInv_injective x (hmem.trans (map_zero _).symm)
  simpa using congrFun h0 0

/-- The line is a proper subspace of each stalk. -/
theorem lineOnUnit_ne_top (x : unitClass.space) : lineOnUnit x ≠ ⊤ := by
  intro h
  have hmem : planeStalkInv x (Pi.single 1 1) ∈ lineOnUnit x := h ▸ Submodule.mem_top
  obtain ⟨w, hw, hwe⟩ := Submodule.mem_map.mp hmem
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hw
  have h1 := congrFun (planeStalkInv_injective x hwe) 1
  simp at h1

/-- Specialization along an equality of points preserves `lineOnUnit`. -/
private theorem stalkSpecializes_mem_lineOnUnit {x y : unitClass.space} (e : y = x)
    (h : @Specializes _ unitClass.space.str y x)
    {v : planeOnUnit.sheaf.presheaf.stalk x} (hv : v ∈ lineOnUnit x) :
    (planeOnUnit.sheaf.presheaf.stalkSpecializes h).hom v ∈ lineOnUnit y := by
  subst e
  rw [TopCat.Presheaf.stalkSpecializes_refl]
  exact hv

/-- The line `ℂ · e₀` is an equivariant sub-local-system of the constant local system `ℂ²` on
the class `{1}` of `ℤ ⋊ Aut(ℤ)`, `G = ℤ` acting trivially: a proper, nonzero one
(`lineOnUnit_ne_bot`, `lineOnUnit_ne_top`), so `ℂ²` is not irreducible (Lusztig, *Hecke algebras
with unequal parameters*, §26.1, p. 123). -/
theorem planeOnUnit_isSub_line : planeOnUnit.IsSubLocalSystem lineOnUnit where
  smul_mem g x v hv := stalkSpecializes_mem_lineOnUnit (unitClass_smul g x)
    (by rw [unitClass_smul]; exact @specializes_refl _ unitClass.space.str x) hv
  exists_section x v hv := by
    obtain ⟨U, hx, s, hs⟩ := TopCat.Presheaf.exists_germ_eq _ v
    refine ⟨U, hx, s, hs, fun y hy => ?_⟩
    obtain rfl := Subsingleton.elim y x
    rw [hs]
    exact hv
  finrank_eventually x := Filter.Eventually.of_forall fun y => by rw [Subsingleton.elim y x]

/-- The point `1` of the class `{1}` of `ℤ ⋊ Aut(ℤ)`. -/
def unitBase : unitClass.space := ⟨1, 1, by simp⟩

/-- The trivial rank-one system `trivialOnUnit` is irreducible (catches an irreducibility
predicate that no system satisfies, e.g. one whose sub-object notion admits every subspace of a
stalk, or one asking some stalk to have rank at least two).
Catalogue: rt-con-dual-group-g-set-equivariant-local-systems-conjugacy-classes. -/
theorem trivialOnUnit_isIrreducible : trivialOnUnit.IsIrreducible :=
  isIrreducible_of_finrank_eq_one _ unitBase (fun _ => ⟨1, Subsingleton.elim _ _⟩) fun x =>
    (constantSheafStalkIso unitClass.space (ModuleCat.of ℂ ℂ) x).toLinearEquiv.finrank_eq.trans
      (Module.finrank_self ℂ)

/-- The constant system `ℂ²` on `{1}`, `ℤ` acting trivially, is not irreducible: the line
`ℂ · e₀` is a proper, nonzero equivariant sub-local-system (catches an irreducibility predicate
without the sub-object clause, or one that tests only the nonzero clause).
Catalogue: rt-con-dual-group-g-set-equivariant-local-systems-conjugacy-classes. -/
theorem not_planeOnUnit_isIrreducible : ¬ planeOnUnit.IsIrreducible := fun h => by
  rcases h.2 lineOnUnit planeOnUnit_isSub_line with h0 | h1
  · exact lineOnUnit_ne_bot unitBase (h0 unitBase)
  · exact lineOnUnit_ne_top unitBase (h1 unitBase)

/-- Lusztig's set `𝒥` for `G̃ = ℤ ⋊ Aut(ℤ)` is nonempty: it contains `({1}, ℂ)` (catches a
`LusztigSet` with no elements, e.g. one built on an unsatisfiable irreducibility predicate).
Catalogue: rt-con-dual-group-g-set-equivariant-local-systems-conjugacy-classes. -/
theorem nonempty_lusztigSet_autInt : Nonempty (LusztigSet ℂ autInt) :=
  ⟨⟨unitClass, Quot.mk _ ⟨trivialOnUnit, trivialOnUnit_isIrreducible⟩⟩⟩

/-- The sign character `m ↦ (-1)^m` of `ℤ` (written multiplicatively). -/
def intSign : Multiplicative ℤ →* ℂ := (Units.coeHom ℂ).comp (zpowersHom ℂˣ (-1))

theorem intSign_ofAdd_one : intSign (Multiplicative.ofAdd 1) = -1 := by simp [intSign]

/-- The rank-one `ℂ`-local system on the class `{1}` of `ℤ ⋊ Aut(ℤ)` with `ℤ` acting on the stalk
`ℂ` through the character `χ`. -/
def charOnUnit (χ : Multiplicative ℤ →* ℂ) :
    TopCat.EquivariantLocalSystem ℂ (Multiplicative ℤ) unitClass.space :=
  ofRep (ModuleCat.of ℂ ℂ) (charRep _ χ)

/-- `charOnUnit χ` is irreducible (rank one on a point). -/
theorem charOnUnit_isIrreducible (χ : Multiplicative ℤ →* ℂ) : (charOnUnit χ).IsIrreducible :=
  isIrreducible_of_finrank_eq_one _ unitBase (fun _ => ⟨1, Subsingleton.elim _ _⟩) fun x =>
    (constantSheafStalkIso unitClass.space (ModuleCat.of ℂ ℂ) x).toLinearEquiv.finrank_eq.trans
      (Module.finrank_self ℂ)

/-- Over the class `{1}` of `ℤ ⋊ Aut(ℤ)`, the irreducible systems on which `ℤ` acts on the stalk
`ℂ` by the characters `1` and `m ↦ (-1)^m` are distinct elements of `𝒥` (catches a quotient that
identifies non-isomorphic equivariant systems, e.g. by the underlying local systems, which here
are equal, or by the total relation).
Catalogue: rt-con-dual-group-g-set-equivariant-local-systems-conjugacy-classes. -/
theorem lusztigSet_charOnUnit_one_ne_intSign :
    (⟨unitClass, Quot.mk _ ⟨charOnUnit 1, charOnUnit_isIrreducible 1⟩⟩ : LusztigSet ℂ autInt) ≠
      ⟨unitClass, Quot.mk _ ⟨charOnUnit intSign, charOnUnit_isIrreducible intSign⟩⟩ := by
  intro h
  obtain ⟨e, he⟩ := LusztigSet.exists_stalkEquiv_of_eq h
  let ι := constantSheafStalkIso unitClass.space (ModuleCat.of ℂ ℂ)
  let ψ : unitClass.space → ℂ → ℂ := fun y w => (ι y).hom.hom (e y ((ι y).inv.hom w))
  have key := congrArg (ι (Multiplicative.ofAdd 1 • unitBase)).hom.hom
    (he (Multiplicative.ofAdd 1) unitBase ((ι unitBase).inv.hom 1))
  change (ι _).hom.hom (e _ ((ι _).inv.hom ((1 : Multiplicative ℤ →* ℂ) _ •
      (ι unitBase).hom.hom ((ι unitBase).inv.hom 1)))) =
    (ι _).hom.hom ((ι _).inv.hom (intSign (Multiplicative.ofAdd 1) •
      (ι unitBase).hom.hom (e unitBase ((ι unitBase).inv.hom 1)))) at key
  rw [stalkIso_hom_inv_apply, stalkIso_hom_inv_apply, MonoidHom.one_apply, one_smul,
    intSign_ofAdd_one, neg_one_smul] at key
  change ψ (Multiplicative.ofAdd 1 • unitBase) 1 = -ψ unitBase 1 at key
  rw [unitClass_smul] at key
  have h0 : ψ unitBase 1 = 0 := by linear_combination key / 2
  have h2 := (ι unitBase).toLinearEquiv.symm.map_eq_zero_iff.mp
    ((e unitBase).map_eq_zero_iff.mp ((ι unitBase).toLinearEquiv.map_eq_zero_iff.mp h0))
  exact one_ne_zero h2

/-- The point `(0, σ)` of the twisted class `{(2m, σ)}` of `ℤ ⋊ Aut(ℤ)`. -/
def twistedBase : twistedIntClass.space := ⟨⟨1, intInv⟩, 1, by simp⟩

/-- `ℤ` acts transitively on `twistedIntClass`. -/
theorem twistedIntClass_exists_smul_eq (x : twistedIntClass.space) :
    ∃ g : Multiplicative ℤ, g • twistedBase = x := by
  obtain ⟨g, hg⟩ := (x : twistedIntClass.carrier).2
  exact ⟨g, Subtype.ext hg⟩

/-- The generator of `ℤ` moves the base point `(0, σ)` of `twistedIntClass` (to `(2, σ)`): the
class has more than one point and `ℤ` acts on it nontrivially. -/
theorem ofAdd_one_smul_twistedBase_ne :
    Multiplicative.ofAdd (1 : ℤ) • twistedBase ≠ twistedBase := fun h => by
  have h' := congrArg (fun c : twistedIntClass.space =>
    Multiplicative.toAdd (c : twistedIntClass.carrier).1.left) h
  change Multiplicative.toAdd (Multiplicative.ofAdd (1 : ℤ)) + 0 +
    -(-Multiplicative.toAdd (Multiplicative.ofAdd (1 : ℤ))) = 0 at h'
  simp at h'

/-- The constant rank-one `ℂ`-local system on the twisted class `{(2m, σ)}` of `ℤ ⋊ Aut(ℤ)`
(discrete, infinitely many points), with `m ∈ ℤ` acting by `(-1)^m` from the stalk at `x` to the
stalk at `m • x`: a `G`-equivariant local system on a `G`-conjugacy class in the non-identity
component of `G̃` (Lusztig, *Hecke algebras with unequal parameters*, §26.1, p. 123). -/
def signOnTwisted :
    TopCat.EquivariantLocalSystem ℂ (Multiplicative ℤ) twistedIntClass.space :=
  ofRep (ModuleCat.of ℂ ℂ) (charRep _ intSign)

/-- The generator of `ℤ` acts on the stalks of `signOnTwisted` by `-1` (read in the
identifications `E_x ≅ ℂ`): the stalk maps are not identities. -/
theorem signOnTwisted_stalkMap_ofAdd_one (x : twistedIntClass.space)
    (v : signOnTwisted.sheaf.presheaf.stalk x) :
    (constantSheafStalkIso twistedIntClass.space (ModuleCat.of ℂ ℂ)
        (Multiplicative.ofAdd 1 • x)).hom.hom
        (signOnTwisted.stalkMap (Multiplicative.ofAdd 1) x v) =
      -(constantSheafStalkIso twistedIntClass.space (ModuleCat.of ℂ ℂ) x).hom.hom v := by
  change (constantSheafStalkIso _ _ _).hom.hom ((constantSheafStalkIso _ _ _).inv.hom
    (intSign (Multiplicative.ofAdd 1) • (constantSheafStalkIso _ _ x).hom.hom v)) = _
  rw [stalkIso_hom_inv_apply, intSign_ofAdd_one, neg_one_smul]

/-- `signOnTwisted` is irreducible (rank one on a single orbit): with `twistedIntClass` it gives an
element of `𝒥` over a class with more than one point. -/
theorem signOnTwisted_isIrreducible : signOnTwisted.IsIrreducible :=
  isIrreducible_of_finrank_eq_one _ twistedBase twistedIntClass_exists_smul_eq fun x =>
    (constantSheafStalkIso twistedIntClass.space (ModuleCat.of ℂ ℂ) x).toLinearEquiv
      |>.finrank_eq.trans (Module.finrank_self ℂ)

/-- Multiplication by `2`, an automorphism of `signOnTwisted` that is not the identity
(`signOnTwistedIsoTwo_stalk`): an isomorphism of equivariant local systems whose stalk maps
intertwine the nontrivial actions (Lusztig, *Hecke algebras with unequal parameters*, §26.1,
p. 123). -/
def signOnTwistedIsoTwo : signOnTwisted.Iso signOnTwisted :=
  smulIso signOnTwisted (Units.mk0 2 two_ne_zero)

/-- The stalk maps of `signOnTwistedIsoTwo` are multiplication by `2`, so it is not the identity:
it moves every nonzero vector. -/
theorem signOnTwistedIsoTwo_stalk (x : twistedIntClass.space)
    (v : signOnTwisted.sheaf.presheaf.stalk x) :
    ((TopCat.Presheaf.stalkFunctor _ x).map
      ((sheafToPresheaf _ _).map signOnTwistedIsoTwo.iso.hom)).hom v = (2 : ℂ) • v :=
  stalk_sheafSmulHom _ _ x v

/-- The constant `ℂ²`-local system on the twisted class `{(2m, σ)}` of `ℤ ⋊ Aut(ℤ)`, with
`m ∈ ℤ` acting diagonally, trivially on `e₀` and by `(-1)^m` on `e₁`. -/
def planeOnTwisted :
    TopCat.EquivariantLocalSystem ℂ (Multiplicative ℤ) twistedIntClass.space :=
  ofRep (ModuleCat.of ℂ (Fin 2 → ℂ)) (diagRep intSign)

/-- The identification `ℂ² ≅ E_x` of the stalks of `planeOnTwisted`. -/
def planeTwistedStalkInv (x : twistedIntClass.space) :
    (Fin 2 → ℂ) →ₗ[ℂ] planeOnTwisted.sheaf.presheaf.stalk x :=
  (constantSheafStalkIso twistedIntClass.space (ModuleCat.of ℂ (Fin 2 → ℂ)) x).inv.hom

private theorem planeTwistedStalkInv_injective (x : twistedIntClass.space) :
    Function.Injective (planeTwistedStalkInv x) :=
  (constantSheafStalkIso twistedIntClass.space (ModuleCat.of ℂ (Fin 2 → ℂ)) x).toLinearEquiv.symm
    |>.injective

/-- The eigenline `ℂ · e₁` (on which `ℤ` acts by the sign character), transported to each stalk
of `planeOnTwisted`. -/
def eigenlineOnTwisted (x : twistedIntClass.space) :
    Submodule ℂ (planeOnTwisted.sheaf.presheaf.stalk x) :=
  (Submodule.span ℂ {(Pi.single 1 1 : Fin 2 → ℂ)}).map (planeTwistedStalkInv x)

/-- The eigenline is a nonzero subspace of each stalk. -/
theorem eigenlineOnTwisted_ne_bot (x : twistedIntClass.space) : eigenlineOnTwisted x ≠ ⊥ := by
  intro h
  have hmem : planeTwistedStalkInv x (Pi.single 1 1) ∈ eigenlineOnTwisted x :=
    Submodule.mem_map_of_mem (Submodule.mem_span_singleton_self _)
  rw [h, Submodule.mem_bot] at hmem
  have h0 := planeTwistedStalkInv_injective x (hmem.trans (map_zero _).symm)
  simpa using congrFun h0 1

/-- The eigenline is a proper subspace of each stalk. -/
theorem eigenlineOnTwisted_ne_top (x : twistedIntClass.space) : eigenlineOnTwisted x ≠ ⊤ := by
  intro h
  have hmem : planeTwistedStalkInv x (Pi.single 0 1) ∈ eigenlineOnTwisted x :=
    h ▸ Submodule.mem_top
  obtain ⟨w, hw, hwe⟩ := Submodule.mem_map.mp hmem
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hw
  have h1 := congrFun (planeTwistedStalkInv_injective x hwe) 0
  simp at h1

/-- The eigenline `ℂ · e₁` is an equivariant sub-local-system of `planeOnTwisted`, stable under
the nontrivial action of `ℤ` (by `(-1)^m`) and moved with the points of the class; it is proper
and nonzero (`eigenlineOnTwisted_ne_bot`, `eigenlineOnTwisted_ne_top`) (Lusztig, *Hecke algebras
with unequal parameters*, §26.1, p. 123). -/
theorem planeOnTwisted_isSub_eigenline :
    planeOnTwisted.IsSubLocalSystem eigenlineOnTwisted :=
  isSubLocalSystem_of_discrete _ _ fun g x v hv => by
    obtain ⟨w, hw, rfl⟩ := Submodule.mem_map.mp hv
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hw
    refine Submodule.mem_map.mpr ⟨(intSign g * c) • Pi.single 1 1,
      Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _), ?_⟩
    change (constantSheafStalkIso twistedIntClass.space (ModuleCat.of ℂ (Fin 2 → ℂ))
      (g • x)).inv.hom ((intSign g * c) • Pi.single 1 1) =
      (constantSheafStalkIso twistedIntClass.space (ModuleCat.of ℂ (Fin 2 → ℂ))
        (g • x)).inv.hom (diagRep intSign g
          ((constantSheafStalkIso twistedIntClass.space (ModuleCat.of ℂ (Fin 2 → ℂ)) x).hom.hom
            ((constantSheafStalkIso twistedIntClass.space (ModuleCat.of ℂ (Fin 2 → ℂ)) x).inv.hom
              (c • Pi.single 1 1))))
    rw [stalkIso_hom_inv_apply]
    congr 1
    funext i
    fin_cases i <;> simp [diagRep, mul_comm]

end Model

end SemidirectProduct

end

