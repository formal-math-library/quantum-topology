import Canon.Lemmas.ComplementaryLemmas.CoordinateDisc
import Canon.Lemmas.Links3.FourManifold.CircleWinding
import Canon.Topology.Sheaves.LocalSystem.Monodromy
import Mathlib.Algebra.DualNumber
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.CategoryTheory.Sites.CoverLifting
import Mathlib.Geometry.RingedSpace.Stalks
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Tactic.Module
import Mathlib.Topology.Sheaves.Sheafify

noncomputable section

universe u

open CategoryTheory TopologicalSpace Opposite

namespace TopCat

variable {X : TopCat.{u}} {k : Type u} [Field k]

/-- The restriction of the constant sheaf `V` to an open `U` is the constant sheaf `V`
on `U` (restriction along an open embedding commutes with sheafification).
Catalogue: rt-def-local-system-5. -/
private def restrictConstantIso (U : Opens X) (V : ModuleCat.{u} k) :
    U.sheafRestrict.obj ((constantSheaf (Opens.grothendieckTopology X) (ModuleCat.{u} k)).obj V) ≅
      (constantSheaf (Opens.grothendieckTopology U) (ModuleCat.{u} k)).obj V := by
  have H : Topology.IsOpenEmbedding
      (TopCat.Hom.hom (TopCat.ofHom (X := TopCat.of U) ⟨_, continuous_subtype_val⟩)) :=
    U.isOpenEmbedding
  have := H.functor_isContinuous
  have : H.isOpenMap.functor.IsCocontinuous (Opens.grothendieckTopology U)
      (Opens.grothendieckTopology X) := by
    rw [H.isOpenMap.adjunction.isCocontinuous_iff_coverPreserving]
    exact coverPreserving_opens_map (X := TopCat.of U) (Y := X)
      (TopCat.ofHom ⟨_, continuous_subtype_val⟩)
  exact ((H.isOpenMap.functor.pushforwardContinuousSheafificationCompatibility (ModuleCat.{u} k)
    (Opens.grothendieckTopology U) (Opens.grothendieckTopology X)).app
      ((Functor.const _).obj V)).symm

/-- The constant sheaf `kⁿ` is a rank-`n` local system (all transition functions are the
identity). Catches a wrong rank in the model fibre (such as `k^{n+1}`).
Catalogue: rt-def-local-system-5. -/
theorem Sheaf.isLocalSystemOfRank_constantSheaf (n : ℕ) :
    Sheaf.IsLocalSystemOfRank ((constantSheaf (Opens.grothendieckTopology X) (ModuleCat.{u} k)).obj
      (ModuleCat.of k (Fin n → k))) n :=
  fun _ => ⟨⊤, _root_.trivial, ⟨restrictConstantIso ⊤ _⟩⟩

/-- (Agreement) A rank-`n` local system is locally constant in the sense of
`Sheaf.IsLocallyConstant`. Catches a rank condition not tied to local constancy.
Catalogue: rt-def-local-system-5. -/
theorem Sheaf.IsLocalSystemOfRank.isLocallyConstant {F : X.Sheaf (ModuleCat.{u} k)} {n : ℕ}
    (h : F.IsLocalSystemOfRank n) : F.IsLocallyConstant := fun x =>
  let ⟨U, hx, ⟨e⟩⟩ := h x
  ⟨U, hx, Sheaf.isConstant_of_iso _ e⟩

/-- (Degenerate) On the empty space every sheaf is a rank-`n` local system, for every `n`.
Catalogue: rt-def-local-system-5. -/
theorem Sheaf.isLocalSystemOfRank_of_isEmpty [IsEmpty X] (F : X.Sheaf (ModuleCat.{u} k)) (n : ℕ) :
    F.IsLocalSystemOfRank n :=
  fun x => isEmptyElim x

/-- (Characterisation) A rank-`0` local system has zero stalks: near each point it is the constant
sheaf of the zero module, which is a zero object (`constantSheaf` is a left adjoint), and stalks
are local. Ties the rank to the sheaf: catches a rank condition `∃ m, F|_U ≅ kᵐ` that forgets `n`.
Catalogue: rt-def-local-system-5. -/
theorem Sheaf.IsLocalSystemOfRank.subsingleton_stalk {F : X.Sheaf (ModuleCat.{u} k)}
    (h : F.IsLocalSystemOfRank 0) (x : X) : Subsingleton (F.presheaf.stalk x) := by
  obtain ⟨U, hx, ⟨e⟩⟩ := h x
  have : (constantSheaf (Opens.grothendieckTopology U) (ModuleCat.{u} k)).IsLeftAdjoint :=
    (constantSheafAdj _ _ Limits.terminalIsTerminal).isLeftAdjoint
  have hG := (constantSheaf (Opens.grothendieckTopology U) (ModuleCat.{u} k)).map_isZero
    (ModuleCat.isZero_of_subsingleton (ModuleCat.of k (Fin 0 → k)))
  have hP := (sheafToPresheaf (Opens.grothendieckTopology U) (ModuleCat.{u} k)).map_isZero
    (hG.of_iso e)
  have : Limits.HasZeroMorphisms (TopCat.Presheaf (ModuleCat.{u} k) (TopCat.of U)) :=
    inferInstanceAs (Limits.HasZeroMorphisms ((Opens U)ᵒᵖ ⥤ ModuleCat.{u} k))
  have hS := (Presheaf.stalkFunctor (ModuleCat.{u} k) (⟨x, hx⟩ : U)).map_isZero hP
  exact ModuleCat.subsingleton_of_isZero
    (hS.of_iso (AlgebraicGeometry.PresheafedSpace.restrictStalkIso
      ⟨X, F.presheaf⟩ U.isOpenEmbedding ⟨x, hx⟩).symm)

/-- The constant sheaf with value an arbitrary `k`-vector space `V` (of any dimension)
is an object of `Shv_loc.const(X)`: `Vect_k` embeds by constant sheaves. Catches a subcategory
demanding finite-dimensional stalks. Catalogue: rt-def-locally-constant-sheaf. -/
theorem Sheaf.locallyConstant_constantSheaf (V : ModuleCat.{u} k) :
    Sheaf.locallyConstant X k
      ((constantSheaf (Opens.grothendieckTopology X) (ModuleCat.{u} k)).obj V) :=
  fun _ => ⟨⊤, _root_.trivial, Sheaf.isConstant_of_iso _ (restrictConstantIso ⊤ V)⟩

/-- (Characterisation) An object of `Shv_loc.const(X)` is a locally constant sheaf, i.e. the
subcategory is cut out by `Sheaf.IsLocallyConstant`. Catches a subcategory that forgets the
property (all sheaves). Catalogue: rt-def-locally-constant-sheaf. -/
theorem LocallyConstantSheaves.isLocallyConstant (F : LocallyConstantSheaves k X) :
    F.obj.IsLocallyConstant :=
  F.property

/-- (Degenerate) On the empty space every sheaf is locally constant.
Catalogue: rt-def-locally-constant-sheaf. -/
theorem Sheaf.locallyConstant_of_isEmpty [IsEmpty X] (F : X.Sheaf (ModuleCat.{u} k)) :
    Sheaf.locallyConstant X k F :=
  fun x => isEmptyElim x

/-- Inner automorphisms are trivial in `Out(Γ)`. Catches a quotient by too small a
subgroup (such as `MulAut Γ ⧸ ⊥`).
Catalogue: rt-con-monodromy-action-fundamental-group-fiber-fibration. -/
theorem _root_.OuterAut.mk_conj {Γ : Type*} [Group Γ] (g : Γ) :
    (QuotientGroup.mk (MulAut.conj g) : OuterAut Γ) = 1 :=
  (QuotientGroup.eq_one_iff _).mpr (Subgroup.subset_normalClosure ⟨g, rfl⟩)

/-- For a commutative group `Γ`, `Aut(Γ) → Out(Γ)` is injective (`Inn(Γ) = 1`). Catches a
quotient by too large a subgroup.
Catalogue: rt-con-monodromy-action-fundamental-group-fiber-fibration. -/
theorem _root_.OuterAut.mk_injective_of_comm {Γ : Type*} [CommGroup Γ] :
    Function.Injective (QuotientGroup.mk : MulAut Γ → OuterAut Γ) := by
  have hN : Subgroup.normalClosure (Set.range (MulAut.conj : Γ →* MulAut Γ)) = ⊥ := by
    rw [eq_bot_iff]
    apply Subgroup.normalClosure_le_normal
    rintro _ ⟨g, rfl⟩
    rw [SetLike.mem_coe, Subgroup.mem_bot]
    ext x
    rw [MulAut.conj_apply, MulAut.one_apply, mul_comm g x, mul_inv_cancel_right]
  intro a b hab
  rw [QuotientGroup.eq, hN, Subgroup.mem_bot, inv_mul_eq_one] at hab
  exact hab

/-- Over a simply connected base the outer monodromy is trivial. Catches a monodromy that
is not a homomorphism. Catalogue: rt-con-monodromy-action-fundamental-group-fiber-fibration. -/
theorem FiberMonodromy.toHom_eq_one {E S : TopCat.{u}} {f : E ⟶ S} {t : S}
    {x : {e : E // f e = t}} [SimplyConnectedSpace S] (M : FiberMonodromy f t x)
    (g : FundamentalGroup S t) : M.toHom g = 1 := by
  rw [Subsingleton.elim g 1, map_one]

/-- (Characterisation) Every loop in the base lifts to a map `[0,1] × X_t → X` over it starting at
the fiber inclusion. Catches a carrier that drops the transport condition.
Catalogue: rt-con-monodromy-action-fundamental-group-fiber-fibration. -/
theorem FiberMonodromy.exists_lift {E S : TopCat.{u}} {f : E ⟶ S} {t : S}
    {x : {e : E // f e = t}} (M : FiberMonodromy f t x) (γ : Path t t) :
    ∃ Φ : C(unitInterval × {e : E // f e = t}, E),
      (∀ s z, f (Φ (s, z)) = γ s) ∧ ∀ z, Φ (0, z) = z.1 := by
  obtain ⟨Φ, -, -, -, h1, h2, -⟩ := M.isTransport γ
  exact ⟨Φ, h1, h2⟩

/-- (Characterisation) A set lies in its Zariski closure.
Catalogue: rt-def-monodromy-group-local-system. -/
theorem _root_.Module.End.subset_zariskiClosure {R M : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] (S : Set (Module.End R M)) : S ⊆ Module.End.zariskiClosure S :=
  fun s hs _ _ h => h s hs

/-- (Non-instance) In `GL₁(ℚ)` the Zariski closure of `{1, -1}` does not contain `2` (`x² - 1`
vanishes on `±1`). Catches a closure taken with affine-linear functions only, for which the
closure of `{1, -1}` is the whole line. Catalogue: rt-def-monodromy-group-local-system. -/
theorem _root_.Module.End.two_not_mem_zariskiClosure :
    algebraMap ℚ (Module.End ℚ ℚ) 2 ∉ Module.End.zariskiClosure {1, -1} := by
  intro h
  let ℓ : Module.Dual ℚ (Module.End ℚ ℚ) := LinearMap.applyₗ (1 : ℚ)
  have hℓ : ∀ g : Module.End ℚ ℚ, ℓ g = g 1 := fun _ => rfl
  have hmem : (⇑ℓ * ⇑ℓ - 1 : Module.End ℚ ℚ → ℚ) ∈ Algebra.adjoin ℚ
      (Set.range fun ℓ : Module.Dual ℚ (Module.End ℚ ℚ) => (ℓ : Module.End ℚ ℚ → ℚ)) :=
    Subalgebra.sub_mem _ (Subalgebra.mul_mem _ (Algebra.subset_adjoin ⟨ℓ, rfl⟩)
      (Algebra.subset_adjoin ⟨ℓ, rfl⟩)) (Subalgebra.one_mem _)
  have := h _ hmem (by rintro s (rfl | rfl) <;> simp [hℓ])
  norm_num [hℓ, Module.algebraMap_end_apply] at this

/-- If the monodromy is trivial (e.g. the trivial rank-one local system), the monodromy
group is trivial. Catches the commutant of the image in place of its Zariski closure.
Catalogue: rt-def-monodromy-group-local-system. -/
theorem Sheaf.Transport.monodromyGroup_eq_singleton {F : X.Sheaf (ModuleCat.{u} k)}
    (T : F.Transport) (x₀ : X) (h : T.monodromy x₀ = 1) : T.monodromyGroup x₀ = {1} := by
  ext g
  rw [Set.mem_singleton_iff]
  constructor
  · intro hg
    by_contra hne
    have hne' : (g : Module.End k (F.presheaf.stalk x₀)) - 1 ≠ 0 :=
      sub_ne_zero.mpr fun e => hne (Units.ext e)
    obtain ⟨ℓ, hℓ⟩ : ∃ ℓ : Module.Dual k (Module.End k (F.presheaf.stalk x₀)),
        ℓ ((g : Module.End k (F.presheaf.stalk x₀)) - 1) ≠ 0 := by
      by_contra! H
      exact hne' ((Module.forall_dual_apply_eq_zero_iff k _).mp H)
    have hmem : (⇑ℓ - algebraMap k _ (ℓ 1)) ∈ Algebra.adjoin k (Set.range
        fun ℓ : Module.Dual k (Module.End k (F.presheaf.stalk x₀)) =>
          (ℓ : Module.End k (F.presheaf.stalk x₀) → k)) :=
      Subalgebra.sub_mem _ (Algebra.subset_adjoin ⟨ℓ, rfl⟩) (Subalgebra.algebraMap_mem _ _)
    have := hg _ hmem (by rintro s ⟨γ, rfl⟩; simp [h])
    apply hℓ
    rw [map_sub]
    simpa [sub_eq_zero] using this
  · rintro rfl φ _ hφ
    exact hφ 1 ⟨1, map_one _⟩

/-- Every invertible monodromy operator lies in the monodromy group. Catches the commutant,
which misses non-central monodromy. Catalogue: rt-def-monodromy-group-local-system. -/
theorem Sheaf.Transport.mem_monodromyGroup {F : X.Sheaf (ModuleCat.{u} k)} (T : F.Transport)
    (x₀ : X) (g : LinearMap.GeneralLinearGroup k (F.presheaf.stalk x₀))
    (hg : (g : Module.End k (F.presheaf.stalk x₀)) ∈ Set.range (T.monodromy x₀)) :
    g ∈ T.monodromyGroup x₀ :=
  fun _ _ hφ => hφ _ hg

/-- (Characterisation) Parallel transport along the arc `a` of a puncture carries the monodromy `ρ`
along its meridian to the monodromy along its loop `c`: `T(a) ∘ ρ = T(c) ∘ T(a)`. Catches a meridian
with the loop reversed. -/
theorem Sheaf.Transport.arc_comp_arcMonodromy {C : Type u} [TopologicalSpace C] [ChartedSpace ℂ C]
    [RiemannSurface C] {ι : Type*} [Finite ι] {p : ι → C} {o : ↥(Set.range p)ᶜ} {k : Type u}
    [CommRing k] {F : (TopCat.of ↥(Set.range p)ᶜ).Sheaf (ModuleCat.{u} k)} (T : F.Transport)
    (A : ArcSystem p o) (i : ι) : T.map (.mk (A.arc i)) ∘ₗ T.arcMonodromy A i =
      T.map (.mk (A.loop i)) ∘ₗ T.map (.mk (A.arc i)) := by
  change T.map (.mk (A.arc i)) ∘ₗ
    T.map (.mk ((A.arc i).trans ((A.loop i).trans (A.arc i).symm))) = _
  rw [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_trans, T.map_trans,
    T.map_trans, ← LinearMap.comp_assoc, ← LinearMap.comp_assoc, ← T.map_trans,
    Path.Homotopic.Quotient.mk_symm, Path.Homotopic.Quotient.symm_trans, T.map_refl,
    LinearMap.id_comp]

/-- (Degenerate witness) The outer monodromy of the identity fibration of a point: trivial base,
trivial fiber, `toHom = 1`. Shows the fields of `FiberMonodromy` are jointly satisfiable. Catalogue: rt-con-monodromy-action-fundamental-group-fiber-fibration. -/
def fiberMonodromyPoint :
    FiberMonodromy (𝟙 (TopCat.of PUnit.{1})) PUnit.unit ⟨PUnit.unit, rfl⟩ where
  toHom := 1
  isTransport γ := by
    refine ⟨⟨fun p => p.2.1, by fun_prop⟩, ContinuousMap.id _, Path.refl _,
      (1 : MulAut (FundamentalGroup _ _)), fun _ _ => rfl, fun _ => rfl, fun _ => rfl,
      fun δ => ?_, ?_⟩
    · exact Subsingleton.elim (α := FundamentalGroup {e : TopCat.of PUnit.{1} // _ = _} _) _ _
    · exact QuotientGroup.mk_one _

/-- The projection `S × F → S` of a product bundle, as a morphism of `TopCat`.
Catalogue: rt-con-monodromy-action-fundamental-group-fiber-fibration. -/
def productBundleProj (S F : TopCat.{0}) : TopCat.of (S × F) ⟶ S :=
  TopCat.ofHom ⟨Prod.fst, continuous_fst⟩

/-- Conjugating by the constant path after the identity map is the identity of `π₁(Y, x)`.
Catalogue: rt-con-monodromy-action-fundamental-group-fiber-fibration. -/
theorem conj_refl_map_id {Y : Type} [TopologicalSpace Y] (x : Y) (δ : FundamentalGroup Y x) :
    FundamentalGroup.fundamentalGroupMulEquivOfPath (Path.refl x).symm
      (FundamentalGroup.map (ContinuousMap.id Y) x δ) = δ := by
  have h1 : (Groupoid.isoEquivHom (FundamentalGroupoid.mk x) (FundamentalGroupoid.mk x)).symm
      ⟦(Path.refl x).symm⟧ = Iso.refl _ := by
    ext; simp [Path.refl_symm]; rfl
  rw [FundamentalGroup.fundamentalGroupMulEquivOfPath, h1]
  change 𝟙 _ ≫ (FundamentalGroupoid.map (ContinuousMap.id Y)).map δ ≫ 𝟙 _ = δ
  rw [Category.id_comp, Category.comp_id]
  induction δ using Quotient.inductionOn with
  | h p => exact congrArg (fun q : Path x x => (⟦q⟧ : FundamentalGroup Y x)) (Path.map_id p)

/-- The outer monodromy of a product bundle `S × F → S` at any base and fiber point:
each loop `γ` lifts to `(s, (t, y)) ↦ (γ s, y)`, whose end map is the identity of the fiber, so
the monodromy is trivial.
Catalogue: rt-con-monodromy-action-fundamental-group-fiber-fibration. -/
def productFiberMonodromy (S F : TopCat.{0}) (t : S)
    (x : {e : TopCat.of (S × F) // productBundleProj S F e = t}) :
    FiberMonodromy (productBundleProj S F) t x where
  toHom := 1
  isTransport γ := by
    refine ⟨⟨fun p => (γ p.1, p.2.1.2), by fun_prop⟩, ContinuousMap.id _, Path.refl _,
      1, fun _ _ => rfl, fun z => ?_, fun z => ?_, fun δ => ?_, ?_⟩
    · obtain ⟨⟨a, b⟩, h⟩ := z
      simp only [ContinuousMap.coe_mk, Path.source]
      exact Prod.ext h.symm rfl
    · obtain ⟨⟨a, b⟩, h⟩ := z
      simp only [ContinuousMap.coe_mk, ContinuousMap.id_apply, Path.target]
      exact Prod.ext h rfl
    · exact (conj_refl_map_id x δ).symm
    · exact QuotientGroup.mk_one _

/-- (Characterisation) Every outer monodromy of a product bundle `S × F → S` is trivial, whatever
lift the law supplies: for a lift `Φ` of a loop, `s ↦ Φ(s, –)` (read in the fibre) is a homotopy
from the identity to the end map `h`, so `h_*` is conjugation by the trajectory `e : x ⇝ h x`
(Mathlib's `Path.Homotopic.map_trans_evalAt`) and `δ ↦ c⁻¹ · h_*(δ) · c` is the inner
automorphism of the loop `e · c⁻¹`. The `isTransport` law thus determines `toHom` here; catches a
law that drops the final equation, under which any `toHom` would pass.
Catalogue: rt-con-monodromy-action-fundamental-group-fiber-fibration. -/
theorem FiberMonodromy.toHom_eq_one_of_productBundleProj {S F : TopCat.{0}} {t : S}
    {x : {e : TopCat.of (S × F) // productBundleProj S F e = t}}
    (M : FiberMonodromy (productBundleProj S F) t x) : M.toHom = 1 := by
  ext g
  obtain ⟨γ, rfl⟩ := Path.Homotopic.Quotient.mk_surjective (FundamentalGroup.toPath g)
  obtain ⟨Φ, h, c, ψ, -, h0, h1, hψ, hM⟩ := M.isTransport γ
  rw [MonoidHom.one_apply, ← hM]
  let H : ContinuousMap.Homotopy (ContinuousMap.id _) h :=
    { toFun := fun p => ⟨(t, (Φ p).2), rfl⟩
      continuous_toFun := by fun_prop
      map_zero_left := fun z => by
        obtain ⟨⟨a, b⟩, hz⟩ := z
        refine Subtype.ext (Prod.ext hz.symm ?_)
        simp [h0]
      map_one_left := fun z => by
        refine Subtype.ext (Prod.ext (h z).2.symm ?_)
        simp [h1] }
  let e' : Path x (h x) := (H.evalAt x).cast rfl rfl
  have key : ψ = MulAut.conj (FundamentalGroup.fromPath (.mk (e'.trans c.symm))) := by
    ext δ
    rw [hψ]
    induction δ using Path.Homotopic.Quotient.ind with
    | mk p =>
      have e : Path.Homotopic.Quotient.mk (p.trans e') =
          Path.Homotopic.Quotient.mk (e'.trans (p.map h.continuous)) :=
        Path.Homotopic.Quotient.eq.mpr (Path.Homotopic.map_trans_evalAt H p)
      change (Path.Homotopic.Quotient.mk c.symm.symm).trans
          ((Path.Homotopic.Quotient.mk (p.map h.continuous)).trans
            (Path.Homotopic.Quotient.mk c.symm)) =
        (Path.Homotopic.Quotient.mk (e'.trans c.symm).symm).trans
          ((Path.Homotopic.Quotient.mk p).trans
            (Path.Homotopic.Quotient.mk (e'.trans c.symm)))
      rw [Path.trans_symm, Path.symm_symm]
      simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.trans_assoc] at e ⊢
      rw [← Path.Homotopic.Quotient.trans_assoc (Path.Homotopic.Quotient.mk p), e,
        Path.Homotopic.Quotient.trans_assoc, ← Path.Homotopic.Quotient.trans_assoc
          (Path.Homotopic.Quotient.mk e'.symm), Path.Homotopic.Quotient.mk_symm e',
        Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.refl_trans]
  rw [key]
  exact OuterAut.mk_conj _

/-- The outer monodromy of the trivial torus bundle `S¹ × S¹ → S¹` (projection to the first
factor) on `π₁` of the fiber `{1} × S¹` over `t = 1`, at the fiber point `(1, 1)`: every loop of
the base lifts to `(s, (1, w)) ↦ (γ s, w)`, and `π₁(S¹, 1) → Out(π₁(S¹, 1))` is trivial, as for
every trivial fibration (Simpson, Moduli II, §6, p. 14). Degenerate (`toHom = 1`, forced by
`FiberMonodromy.toHom_eq_one_of_productBundleProj`), so it is not a model of `FiberMonodromy`.
Catalogue: rt-con-monodromy-action-fundamental-group-fiber-fibration. -/
def torusFiberMonodromy :
    FiberMonodromy (productBundleProj (TopCat.of Circle) (TopCat.of Circle)) (1 : Circle)
      ⟨((1 : Circle), (1 : Circle)), rfl⟩ :=
  productFiberMonodromy _ _ _ _

end TopCat

namespace Representation

variable {X : TopCat.{u}} {k : Type u} [CommRing k] {V : Type u} [AddCommGroup V] [Module k V]
  {x₀ : X}

/-- (Test, existence half) For the trivial representation, every constant family is a section
of the associated local system over any open. Catches a carrier on which constants fail to be
sections. Catalogue: rt-con-local-system-associated-representation-fundamental-group. -/
theorem exists_localSystem_const (U : Opens X) (v : V) :
    ∃ s : ((1 : Representation k (FundamentalGroup X x₀) V).localSystemSheaf).presheaf.obj (op U),
      ∀ y γ, s.1 y γ = v :=
  ⟨⟨fun _ _ => v, show _ ∧ _ from ⟨fun _ _ _ => by simp,
    fun y => ⟨U, y.2, le_rfl, fun _ _ _ _ _ => rfl⟩⟩⟩, fun _ _ => rfl⟩

/-- (Characterisation) The value of a section at one path class determines its whole fibre:
`f y γ' = σ([γ' γ⁻¹])⁻¹ (f y γ)` (the fibre of `X̃` is a `π₁`-torsor). Catches a carrier that
drops the `π₁`-equivariance.
Catalogue: rt-con-local-system-associated-representation-fundamental-group. -/
theorem localSystemSections_apply_eq (σ : Representation k (FundamentalGroup X x₀) V)
    {U : Opens X} {f : ∀ y : U, Path.Homotopic.Quotient x₀ y.1 → V}
    (hf : f ∈ σ.localSystemSections U) (y : U) (γ γ' : Path.Homotopic.Quotient x₀ y.1) :
    f y γ' = σ (FundamentalGroup.fromPath (γ'.trans γ.symm))⁻¹ (f y γ) := by
  obtain ⟨h, -⟩ := hf
  have e : (γ'.trans γ.symm).trans γ = γ' := by
    rw [Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
      Path.Homotopic.Quotient.trans_refl]
  calc f y γ' = f y ((γ'.trans γ.symm).trans γ) := by rw [e]
    _ = _ := h y _ γ

/-- (Characterisation) Sections of `X̃ ×_{π₁} V` over `U` are `π₁`-equivariant:
`s y (g·γ) = σ(g)⁻¹ (s y γ)`. Catches a sheaf built from the wrong representation (such as the trivial one) and a carrier that drops the equivariance.
Catalogue: rt-con-local-system-associated-representation-fundamental-group. -/
theorem localSystemSheaf_apply (σ : Representation k (FundamentalGroup X x₀) V) (U : Opens X)
    (s : σ.localSystemSheaf.presheaf.obj (op U)) (y : U) (g : FundamentalGroup X x₀)
    (γ : Path.Homotopic.Quotient x₀ y.1) : s.1 y (g.toPath.trans γ) = σ g⁻¹ (s.1 y γ) :=
  s.2.1 y g γ

/-- The two-point indiscrete space (every map into it is continuous, so it is path connected
with every path inside its only nonempty open set). -/
def indiscreteTwo : TopCat.{0} := @TopCat.of Bool ⊤

/-- (Non-instance) On the two-point indiscrete space a family that is `v ≠ 0` over one point and
`0` over the other (`cond`) is not a section: it is not locally constant along the path
between them. Catches a carrier that drops local path invariance.
Catalogue: rt-con-local-system-associated-representation-fundamental-group. -/
theorem not_mem_localSystemSections_indiscreteTwo {k V : Type} [CommRing k] [AddCommGroup V]
    [Module k V] (σ : Representation k (FundamentalGroup indiscreteTwo false) V) (v : V)
    (hv : v ≠ 0) :
    (fun y _ => cond y.1 v 0 :
      ∀ y : (⊤ : Opens indiscreteTwo), Path.Homotopic.Quotient (X := indiscreteTwo) false y.1 → V) ∉
        σ.localSystemSections ⊤ := by
  rintro ⟨-, h⟩
  obtain ⟨W, hW, -, hinv⟩ := h ⟨false, _root_.trivial⟩
  have hWtop : ∀ y : indiscreteTwo, y ∈ W := by
    rcases (TopologicalSpace.isOpen_top_iff (W : Set indiscreteTwo)).mp W.2 with h0 | h1
    · have h' : false ∈ (W : Set indiscreteTwo) := hW
      rw [h0] at h'
      exact ((Set.mem_empty_iff_false _).mp h').elim
    · intro y
      have h' : y ∈ (W : Set indiscreteTwo) := by rw [h1]; exact Set.mem_univ y
      exact h'
  let β : Path (X := indiscreteTwo) false true :=
    { toFun := fun t => decide ((t : ℝ) ≠ 0)
      continuous_toFun := continuous_top
      source' := by show (decide (((0 : unitInterval) : ℝ) ≠ 0) : Bool) = false; simp
      target' := by show (decide (((1 : unitInterval) : ℝ) ≠ 0) : Bool) = true; simp }
  have := hinv ⟨false, _root_.trivial⟩ ⟨true, _root_.trivial⟩ β (fun _ => hWtop _)
    (Path.Homotopic.Quotient.refl (X := indiscreteTwo) false)
  simp at this
  exact hv this

end Representation

namespace CategoryTheory

/-- A series `Σ g i • a^(i+1)` truncated at the nilpotency class of `a` equals its
truncation at any `N` with `a^N = 0`.
Catalogue: rt-def-logarithm-monodromy-f-loop-rotation-g-m-action. -/
private theorem sum_range_nilpotencyClass {A : Type*} [Ring A] [Module ℚ A] (g : ℕ → ℚ) (a : A)
    (N : ℕ) (hN : a ^ N = 0) : ∑ i ∈ Finset.range (nilpotencyClass a), g i • a ^ (i + 1) =
      ∑ i ∈ Finset.range N, g i • a ^ (i + 1) := by
  have hle : nilpotencyClass a ≤ N := csInf_le' hN
  rw [← Finset.sum_range_add_sum_Ico _ hle, Finset.sum_eq_zero (s := Finset.Ico _ N), add_zero]
  intro i hi
  rw [pow_eq_zero_of_le (by have := (Finset.mem_Ico.1 hi).1; omega)
    (pow_nilpotencyClass ⟨N, hN⟩), smul_zero]

/-- (Characterisation) If `a³ = 0` then `log(1 + a) = a - a²/2`. Catches a wrong sign or wrong
coefficients in the series.
Catalogue: rt-def-logarithm-monodromy-f-loop-rotation-g-m-action. -/
theorem logOneAdd_of_pow_three {A : Type*} [Ring A] [Module ℚ A] (a : A) (h : a ^ 3 = 0) :
    IsNilpotent.logOneAdd a = a - (1 / 2 : ℚ) • a ^ 2 := by
  rw [IsNilpotent.logOneAdd, sum_range_nilpotencyClass _ a 3 h]
  norm_num [Finset.sum_range_succ, h]
  try module

variable {C : Type*} [Category C] [Preadditive C] [Linear ℚ C]

/-- (Characterisation) If `(m - 1)² = 0` then `μ_F = m - 1`. Catches a logarithm of the inverse
monodromy or of the wrong sign.
Catalogue: rt-def-logarithm-monodromy-f-loop-rotation-g-m-action. -/
theorem UnipotentMonodromy.log_of_sq {F : C} (M : UnipotentMonodromy F)
    (h : (M.monodromy.hom - 𝟙 F) ≫ (M.monodromy.hom - 𝟙 F) = 0) :
    M.log = M.monodromy.hom - 𝟙 F := by
  rw [UnipotentMonodromy.log, IsNilpotent.logOneAdd]
  set a : End F := M.monodromy.hom - 𝟙 F
  have h2 : a ^ 2 = 0 := by rw [pow_two, End.mul_def]; exact h
  rw [sum_range_nilpotencyClass _ a 2 h2]
  norm_num [Finset.sum_range_succ, h2]

/-- Multiplication by `2` on `ℚ` is not unipotent (`2 - 1 = 1` is not nilpotent).
Catalogue: rt-def-logarithm-monodromy-f-loop-rotation-g-m-action. -/
private theorem not_isNilpotent_two_smul_sub_one :
    ¬ IsNilpotent ((2 : ℚ) • 𝟙 (ModuleCat.of ℚ ℚ) - 𝟙 _ : End (ModuleCat.of ℚ ℚ)) := by
  rintro ⟨n, hn⟩
  have e : ((2 : ℚ) • 𝟙 (ModuleCat.of ℚ ℚ) - 𝟙 _ : End (ModuleCat.of ℚ ℚ)) = 1 := by
    rw [two_smul, add_sub_cancel_right]; rfl
  rw [e, one_pow, End.one_def] at hn
  have := congrArg (fun f : End (ModuleCat.of ℚ ℚ) => f.hom (1 : ℚ)) hn
  simp at this

/-- (Non-instance) The monodromy `2` on `ℚ` is not unipotent, so it carries no
`UnipotentMonodromy`. Catches a structure that drops the unipotence law.
Catalogue: rt-def-logarithm-monodromy-f-loop-rotation-g-m-action. -/
theorem UnipotentMonodromy.not_exists_two :
    ¬ ∃ M : UnipotentMonodromy (ModuleCat.of ℚ ℚ), M.monodromy.hom = (2 : ℚ) • 𝟙 _ := by
  rintro ⟨M, hM⟩
  have := M.isNilpotent
  rw [hM] at this
  exact not_isNilpotent_two_smul_sub_one this

/-- (Non-instance) No unipotent `ℤ`-monodromic structure on `ℚ`-vector spaces has `m_1 = 2` on
`ℚ`. Catches a structure that drops objectwise unipotence.
Catalogue: rt-con-log-monodromy-action-sym-p-i0-i0. -/
theorem UnipotentMonodromicAction.not_exists_two :
    ¬ ∃ M : UnipotentMonodromicAction ℤ (ModuleCat.{0} ℚ),
      (M.monodromy (.ofAdd 1)).hom.app (ModuleCat.of ℚ ℚ) = (2 : ℚ) • 𝟙 _ := by
  rintro ⟨M, hM⟩
  have := M.isNilpotent 1 (ModuleCat.of ℚ ℚ)
  rw [hM] at this
  exact not_isNilpotent_two_smul_sub_one this

/-- (Degenerate) Trivial monodromy has zero logarithm.
Catalogue: rt-def-logarithm-monodromy-f-loop-rotation-g-m-action. -/
theorem UnipotentMonodromy.log_eq_zero {F : C} (M : UnipotentMonodromy F)
    (h : M.monodromy = Iso.refl F) : M.log = 0 := by
  simp [UnipotentMonodromy.log, IsNilpotent.logOneAdd, h]

/-- (Characterisation) If `(m_λ - 1)² = 0` on `F` then `(log m_λ)_F = m_λ - 1`. Catches the
log-monodromy of `-λ` in place of `λ`. Catalogue: rt-con-log-monodromy-action-sym-p-i0-i0. -/
theorem UnipotentMonodromicAction.logMonodromy_app_of_sq {Λ : Type*} [AddCommGroup Λ]
    (M : UnipotentMonodromicAction Λ C) (l : Λ) (F : C)
    (h : ((M.monodromy (.ofAdd l)).hom.app F - 𝟙 _) ≫
      ((M.monodromy (.ofAdd l)).hom.app F - 𝟙 _) = 0) :
    (M.logMonodromy l).app F = (M.monodromy (.ofAdd l)).hom.app F - 𝟙 _ := by
  change IsNilpotent.logOneAdd (A := End F) _ = _
  rw [IsNilpotent.logOneAdd]
  set a : End F := (M.monodromy (.ofAdd l)).hom.app F - 𝟙 _
  have h2 : a ^ 2 = 0 := by rw [pow_two, End.mul_def]; exact h
  rw [sum_range_nilpotencyClass _ a 2 h2]
  norm_num [Finset.sum_range_succ, h2]

/-- (Degenerate) The log-monodromy of `λ = 0` is zero (`m_0 = 1`). Catches a monodromy that is
not a homomorphism in `λ`. Catalogue: rt-con-log-monodromy-action-sym-p-i0-i0. -/
theorem UnipotentMonodromicAction.logMonodromy_zero {Λ : Type*} [AddCommGroup Λ]
    (M : UnipotentMonodromicAction Λ C) : M.logMonodromy 0 = 0 := by
  ext F
  have h1 : (1 : Aut (𝟭 C)) = Iso.refl _ := rfl
  simp [UnipotentMonodromicAction.logMonodromy, IsNilpotent.logOneAdd, h1]

/-- The unipotent Jordan block `m = [[1, 1], [0, 1]]`, `(a, b) ↦ (a + b, b)`, on `ℚ²`: a unipotent
monodromy with `(m - 1)² = 0` and `m ≠ 1` (`jordanBlockMonodromy_ne_refl`), the monodromy of the
rank-two unipotent local system on `𝔾_m`.
Catalogue: rt-def-logarithm-monodromy-f-loop-rotation-g-m-action. -/
def jordanBlockMonodromy : UnipotentMonodromy (ModuleCat.of ℚ (ℚ × ℚ)) where
  monodromy :=
    { hom := ModuleCat.ofHom (LinearMap.id + LinearMap.inl ℚ ℚ ℚ ∘ₗ LinearMap.snd ℚ ℚ ℚ)
      inv := ModuleCat.ofHom (LinearMap.id - LinearMap.inl ℚ ℚ ℚ ∘ₗ LinearMap.snd ℚ ℚ ℚ)
      hom_inv_id := by ext <;> simp
      inv_hom_id := by ext <;> simp }
  isNilpotent := ⟨2, by
    rw [pow_two, End.mul_def]
    refine ModuleCat.hom_ext (LinearMap.ext fun v => ?_)
    simp⟩

/-- The Jordan block is not the identity, so `jordanBlockMonodromy` is non-degenerate.
Catalogue: rt-def-logarithm-monodromy-f-loop-rotation-g-m-action. -/
theorem jordanBlockMonodromy_ne_refl : jordanBlockMonodromy.monodromy ≠ Iso.refl _ := by
  intro h
  have := congrArg (fun e : Aut (ModuleCat.of ℚ (ℚ × ℚ)) => e.hom.hom ((0 : ℚ), (1 : ℚ))) h
  simp [jordanBlockMonodromy] at this

/-- The unit `1 + l ε` of the dual numbers `ℚ[ε]`, `ε² = 0`.
Catalogue: rt-con-log-monodromy-action-sym-p-i0-i0. -/
def dualNumberUnit (l : ℤ) : (DualNumber ℚ)ˣ where
  val := 1 + (l : ℚ) • DualNumber.eps
  inv := 1 - (l : ℚ) • DualNumber.eps
  val_inv := by ext <;> simp
  inv_val := by ext <;> simp

/-- `(1 + (a + b) ε) = (1 + a ε)(1 + b ε)`.
Catalogue: rt-con-log-monodromy-action-sym-p-i0-i0. -/
theorem dualNumberUnit_add (a b : ℤ) :
    dualNumberUnit (a + b) = dualNumberUnit a * dualNumberUnit b := by
  ext <;> simp [dualNumberUnit]; ring

/-- The unipotent `ℤ`-monodromic structure on `ℚ[ε]`-modules, `ε² = 0`: `m_l` is multiplication
by `(1 + ε)^l = 1 + l ε`, so `m_l - 1 = l ε` squares to zero, and `m_1 ≠ 1`
(`dualNumberMonodromicAction_ne_one`); `log m_1 = ε`.
Catalogue: rt-con-log-monodromy-action-sym-p-i0-i0. -/
def dualNumberMonodromicAction : UnipotentMonodromicAction ℤ (ModuleCat.{0} (DualNumber ℚ)) where
  monodromy :=
    { toFun := fun l => NatIso.ofComponents
        (fun M => (LinearEquiv.smulOfUnit (dualNumberUnit l.toAdd) : M ≃ₗ[_] M).toModuleIso)
        (fun f => ModuleCat.hom_ext (LinearMap.ext fun x =>
          (f.hom.map_smul (dualNumberUnit _ : DualNumber ℚ) x).symm))
      map_one' := by
        refine Iso.ext (NatTrans.ext (funext fun M =>
          ModuleCat.hom_ext (LinearMap.ext fun x => ?_)))
        change (dualNumberUnit 0 : DualNumber ℚ) • x = x
        simp [dualNumberUnit]
      map_mul' := fun a b => by
        refine Iso.ext (NatTrans.ext (funext fun M =>
          ModuleCat.hom_ext (LinearMap.ext fun x => ?_)))
        change (dualNumberUnit (a.toAdd + b.toAdd) : DualNumber ℚ) • x =
          (dualNumberUnit a.toAdd : DualNumber ℚ) • (dualNumberUnit b.toAdd : DualNumber ℚ) • x
        rw [← mul_smul, ← Units.val_mul, ← dualNumberUnit_add] }
  isNilpotent l M := ⟨2, by
    rw [pow_two, End.mul_def]
    refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
    change (dualNumberUnit l : DualNumber ℚ) • ((dualNumberUnit l : DualNumber ℚ) • x - x) -
      ((dualNumberUnit l : DualNumber ℚ) • x - x) = 0
    have e : (dualNumberUnit l : DualNumber ℚ) = 1 + (l : ℚ) • DualNumber.eps := rfl
    have hsq : ((l : ℚ) • DualNumber.eps : DualNumber ℚ) * ((l : ℚ) • DualNumber.eps) = 0 := by
      ext <;> simp
    rw [e, smul_sub, ← mul_smul, add_mul, mul_add, mul_add, hsq]
    simp only [one_mul, mul_one, add_zero, add_smul, one_smul]
    abel⟩

/-- The generator acts non-trivially, so `dualNumberMonodromicAction` is non-degenerate.
Catalogue: rt-con-log-monodromy-action-sym-p-i0-i0. -/
theorem dualNumberMonodromicAction_ne_one :
    dualNumberMonodromicAction.monodromy (.ofAdd 1) ≠ 1 := by
  intro h
  have := congrArg (fun e : Aut (𝟭 (ModuleCat.{0} (DualNumber ℚ))) =>
    (e.hom.app (ModuleCat.of (DualNumber ℚ) (DualNumber ℚ))).hom (1 : DualNumber ℚ)) h
  change (dualNumberUnit 1 : DualNumber ℚ) • (1 : DualNumber ℚ) = 1 at this
  have h2 := congrArg TrivSqZeroExt.snd this
  simp [dualNumberUnit] at h2

end CategoryTheory

namespace ComplementaryLemmas.ArcSystem

open FundamentalGroup Metric Set TopCat
open scoped Manifold ContDiff

variable {C : Type u} [TopologicalSpace C] [ChartedSpace ℂ C] [RiemannSurface C] {ι : Type*}
  [Finite ι] {p : ι → C} {o : ↥(range p)ᶜ}

/-- The disc about a puncture contains no other puncture. -/
theorem eq_of_mem_disc (A : ArcSystem p o) {i j : ι}
    (h : p j ∈ (A.coord i).symm '' closedBall 0 1) : i = j := by
  by_contra hij
  exact disjoint_left.1 (A.disjoint_disc i j hij) h
    ⟨0, mem_closedBall_self zero_le_one, A.coord_symm_zero j⟩

/-- The punctures of an arc system are distinct. -/
theorem injective (A : ArcSystem p o) : Function.Injective p := fun i _ h =>
  eq_of_mem_disc A ⟨0, mem_closedBall_self zero_le_one, (A.coord_symm_zero i).trans h⟩

/-- The meridian of a puncture represents the boundary of its disc as a free loop. -/
theorem representsLoop_meridian (A : ArcSystem p o) (i : ι) {γ : C(Circle, ↥(range p)ᶜ)}
    (hγ : ∀ z, (γ z : C) = (A.coord i).symm z) : RepresentsLoop (A.meridian i) γ := by
  have h := Published2.PuncturedPlane.representsLoop_trans_symm (A.arc i) (A.loop i) γ fun t =>
    Subtype.ext ((hγ _).trans (A.coe_loop i t).symm)
  rwa [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_trans,
    Path.Homotopic.Quotient.trans_assoc, ← Path.Homotopic.Quotient.mk_trans,
    ← Path.Homotopic.Quotient.mk_trans] at h

/-- In the plane, the meridian of a puncture represents a small round circle about it, run
counterclockwise, as it is asked of the members of a geometric basis. -/
theorem exists_circle {p : ι → ℂ} {o : ↥(range p)ᶜ} (A : ArcSystem p o) (i : ι) :
    ∃ (r : ℝ) (γ : C(Circle, ↥(range p)ᶜ)), closedBall (p i) r ∩ range p = {p i} ∧
      (∀ z, (γ z : ℂ) = p i + r * z) ∧ RepresentsLoop (A.meridian i) γ := by
  have hdisc : ∀ z ∈ closedBall (0 : ℂ) 1, (A.coord i).symm z ∈ range p → z = 0 := by
    rintro z hz ⟨j, hj⟩
    obtain rfl := eq_of_mem_disc A ⟨z, hz, hj.symm⟩
    exact (A.coord i).symm.injOn (A.closedBall_subset_target i hz)
      (A.closedBall_subset_target i (mem_closedBall_self zero_le_one))
      (hj.symm.trans (A.coord_symm_zero i).symm)
  have hball : ∀ z : Circle, (z : ℂ) ∈ closedBall (0 : ℂ) 1 := fun z => by
    rw [mem_closedBall_zero_iff, Circle.norm_coe]
  let γ : C(Circle, ↥(range p)ᶜ) :=
    ⟨fun z => ⟨(A.coord i).symm z, fun h => z.coe_ne_zero (hdisc z (hball z) h)⟩,
      ((A.coord i).symm.continuousOn.comp_continuous (by fun_prop) fun z =>
        A.closedBall_subset_target i (hball z)).subtype_mk _⟩
  obtain ⟨r, γ', hr, hγ', h⟩ := CoordinateDisc.exists_homotopic_circle (finite_range p)
    (A.coord_mem_maximalAtlas i) (A.closedBall_subset_target i)
    ⟨i, (A.coord_symm_zero i).symm⟩ hdisc (γ := γ) fun _ => rfl
  rw [A.coord_symm_zero] at hr hγ'
  exact ⟨r, γ', hr, hγ', (representsLoop_meridian A i fun _ => rfl).of_homotopic h⟩

/-- In the plane no meridian is trivial. Catches an arc system with constant loops. -/
theorem meridian_ne_one {p : ι → ℂ} {o : ↥(range p)ᶜ} (A : ArcSystem p o) (i : ι) :
    A.meridian i ≠ 1 := by
  intro h
  obtain ⟨r, γ, hr, hγ, hm⟩ := exists_circle A i
  have h0 : r ≠ 0 := by
    rintro rfl
    exact (γ 1).2 ⟨i, by simp [hγ]⟩
  exact Published3.CircleWinding.norm_lt_of_representsLoop ⟨((↑) : ↥(range p)ᶜ → ℂ),
      continuous_subtype_val⟩ (a := p i) (fun y hy => y.2 ⟨i, hy.symm⟩) hm
    ((representsLoop_const_iff o).2 ⟨Joined.refl o, h⟩) (ρ := r) hγ (m' := o) (ρ' := 0)
    (fun z => by simp) (by simpa using h0) (by
      rw [norm_zero, norm_pos_iff, sub_ne_zero]
      exact fun h => o.2 ⟨i, h⟩)

section RealPunctures

variable {c : ι → ℂ} {ρ : ℝ} {b : ↥(range c)ᶜ}

omit [Finite ι] in
/-- The points of the segment from `b` to the lowest point of the disc of radius `ρ` about a
point of the real line lie below the disc, except for the last one. -/
theorem lineMap_im (him : ∀ i, (c i).im = 0) (hb : (b : ℂ).im < -ρ) (i : ι) (t : unitInterval) :
    (AffineMap.lineMap (b : ℂ) (c i - ρ * Complex.I) (t : ℝ) : ℂ).im ≤ -ρ ∧
      ((AffineMap.lineMap (b : ℂ) (c i - ρ * Complex.I) (t : ℝ) : ℂ).im = -ρ → t = 1) := by
  have h : (AffineMap.lineMap (b : ℂ) (c i - ρ * Complex.I) (t : ℝ) : ℂ).im =
      (1 - t) * (b : ℂ).im + t * (-ρ) := by
    simp [AffineMap.lineMap_apply_module, him]
  have h1 := t.2.2
  rw [h]
  refine ⟨by nlinarith, fun he => Subtype.ext (le_antisymm h1 ?_)⟩
  by_contra! hlt
  have : (t : ℝ) < 1 := hlt
  nlinarith

/-- The arc system of finitely many points of the real line, seen from a point `b` below it. The
discs have the radius `ρ`, and the arcs are the straight segments to their lowest points. -/
def ofReal (him : ∀ i, (c i).im = 0) (hρ : 0 < ρ)
    (hdist : ∀ i j, i ≠ j → 2 * ρ < dist (c i) (c j)) (hb : (b : ℂ).im < -ρ) : ArcSystem c b :=
  have hw : -(ρ * Complex.I) ≠ 0 := by simpa using hρ.ne'
  have hnorm : ‖-(ρ * Complex.I)‖ = ρ := by
    rw [norm_neg, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg hρ.le]
  have hnot : ∀ z : ℂ, z.im < 0 → z ∉ range c := by
    rintro _ hz ⟨i, rfl⟩
    exact hz.ne (him i)
  { point := fun i => ⟨c i - ρ * Complex.I, hnot _ (by simpa [him] using hρ)⟩
    arc := fun i => {
      toFun := fun t => ⟨AffineMap.lineMap (b : ℂ) (c i - ρ * Complex.I) (t : ℝ),
        hnot _ ((lineMap_im him hb i t).1.trans_lt (by linarith))⟩
      continuous_toFun := by fun_prop
      source' := Subtype.ext (by simp)
      target' := Subtype.ext (by simp) }
    loop := fun i => {
      toFun := fun t => ⟨c i + Circle.exp (2 * Real.pi * t) * -(ρ * Complex.I), by
        rintro ⟨j, hj⟩
        have hd : dist (c i) (c j) = ρ := by
          rw [hj, dist_eq_norm, sub_add_cancel_left, norm_neg, norm_mul, Circle.norm_coe, one_mul,
            hnorm]
        by_cases hij : i = j
        · rw [hij, dist_self] at hd
          exact hρ.ne hd
        · linarith [hdist i j hij]⟩
      continuous_toFun := by fun_prop
      source' := Subtype.ext (by simp [sub_eq_add_neg])
      target' := Subtype.ext (by simp [sub_eq_add_neg]) }
    coord := fun i => CoordinateDisc.round (c i) hw
    coord_mem_maximalAtlas := fun i => CoordinateDisc.round_mem_maximalAtlas _ hw
    closedBall_subset_target := fun i => subset_univ _
    coord_symm_zero := fun i => by simp [CoordinateDisc.round_symm]
    coe_loop := fun _ _ => rfl
    disjoint_disc := fun i j hij => by
      rw [CoordinateDisc.image_round, CoordinateDisc.image_round, hnorm]
      exact closedBall_disjoint_closedBall (by linarith [hdist i j hij])
    injective_arc := fun i s t h => by
      have hne : (b : ℂ) ≠ c i - ρ * Complex.I := fun hbe => by
        rw [hbe] at hb
        simp [him] at hb
      exact Subtype.ext (AffineMap.lineMap_injective ℝ hne (congrArg Subtype.val h))
    eq_zero_of_arc_eq_arc := fun i j s t hij h => by
      have h' : (AffineMap.lineMap (b : ℂ) (c i - ρ * Complex.I) (s : ℝ) : ℂ) =
        AffineMap.lineMap (b : ℂ) (c j - ρ * Complex.I) (t : ℝ) := congrArg Subtype.val h
      have him' := congrArg Complex.im h'
      have hre := congrArg Complex.re h'
      simp [AffineMap.lineMap_apply_module, him] at him' hre
      have hst : (s : ℝ) = t := by
        have : ((s : ℝ) - t) * (-ρ - (b : ℂ).im) = 0 := by linear_combination him'
        rcases mul_eq_zero.1 this with h | h <;> linarith
      have hij' : (c i).re ≠ (c j).re := fun hr => by
        have := hdist i j hij
        rw [Complex.ext hr ((him i).trans (him j).symm), dist_self] at this
        linarith
      rw [← hst] at hre
      have : (s : ℝ) * ((c i).re - (c j).re) = 0 := by linear_combination hre
      exact Subtype.ext ((mul_eq_zero.1 this).resolve_right (sub_ne_zero.2 hij'))
    eq_one_of_arc_mem_disc := fun i j t h => by
      rw [CoordinateDisc.image_round, hnorm, mem_closedBall] at h
      have h1 := lineMap_im him hb i t
      have h2 : |(AffineMap.lineMap (b : ℂ) (c i - ρ * Complex.I) (t : ℝ) : ℂ).im| ≤ ρ := by
        have h3 := (Complex.abs_im_le_norm _).trans ((dist_eq_norm _ _).symm.trans_le h)
        rwa [Complex.sub_im, him j, sub_zero] at h3
      have ht : t = 1 := h1.2 (le_antisymm h1.1 (abs_le.1 h2).1)
      refine ⟨by_contra fun hij => ?_, ht⟩
      have h4 := hdist i j hij
      have h5 : dist (c i) (c i - ρ * Complex.I) = ρ := by
        rw [dist_eq_norm, sub_sub_cancel, ← norm_neg, hnorm]
      have h6 : dist (c i - ρ * Complex.I) (c j) ≤ ρ := by simpa [ht] using h
      linarith [dist_triangle (c i) (c i - ρ * Complex.I) (c j)] }

/-- The meridians of these arcs are the standard generators of the fundamental group of the punctured
plane. -/
theorem meridian_ofReal (him : ∀ i, (c i).im = 0) (hρ : 0 < ρ)
    (hdist : ∀ i j, i ≠ j → 2 * ρ < dist (c i) (c j)) (hb : (b : ℂ).im < -ρ) (i : ι) :
    (ofReal him hρ hdist hb).meridian i =
      Published2.PuncturedPlane.standardGenerator (V := range c) (c := c i) (ρ := ρ)
        (forall_mem_range.2 him) (by linarith) hρ (by
          refine subset_antisymm ?_
            (singleton_subset_iff.2 ⟨mem_closedBall_self hρ.le, mem_range_self i⟩)
          rintro _ ⟨hj, j, rfl⟩
          by_contra hij
          have := hdist j i fun h => hij (congrArg c h)
          linarith [mem_closedBall.1 hj]) := by
  rw [TopCat.ArcSystem.meridian, Published2.PuncturedPlane.standardGenerator,
    Published2.PuncturedPlane.meridian, Path.Homotopic.Quotient.mk_trans,
    Path.Homotopic.Quotient.mk_trans, ← Path.Homotopic.Quotient.trans_assoc,
    Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_trans]
  congr 4
  ext t
  simp [ofReal, Circle.coe_exp]

/-- The fundamental group of the punctured plane is free on the meridians of these arcs. -/
theorem exists_mulEquiv_ofReal (him : ∀ i, (c i).im = 0) (hρ : 0 < ρ)
    (hdist : ∀ i j, i ≠ j → 2 * ρ < dist (c i) (c j)) (hb : (b : ℂ).im < -ρ) :
    ∃ ψ : FundamentalGroup ↥(range c)ᶜ b ≃* FreeGroup ↥(range c),
      ∀ i, ψ ((ofReal him hρ hdist hb).meridian i) = .of ⟨c i, mem_range_self i⟩ := by
  obtain ⟨ψ, hψ⟩ := Published2.PuncturedPlane.exists_mulEquiv_standardGenerator (finite_range c)
    (forall_mem_range.2 him) (b := b) (by linarith)
  refine ⟨ψ, fun i => ?_⟩
  rw [meridian_ofReal]
  exact hψ ⟨c i, mem_range_self i⟩ ρ hρ _

end RealPunctures

end ComplementaryLemmas.ArcSystem

end
