import Mathlib.Algebra.Category.Grp.FilteredColimits
import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackContinuous
import Mathlib.Algebra.Category.Ring.Limits
import Mathlib.CategoryTheory.Sites.LeftExact
import Mathlib.Data.Complex.Basic
import Mathlib.RepresentationTheory.Basic
import Mathlib.Topology.Algebra.MulAction
import Mathlib.Topology.LocallyConstant.Algebra
import Mathlib.Topology.Sheaves.SheafCondition.Sites
import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing
import Mathlib.Topology.Sheaves.Stalks

universe u v w

open CategoryTheory Opposite TopologicalSpace Topology Pointwise

/-- An l-space: a Hausdorff space whose compact open subsets form a basis of the topology
(equivalently, locally compact, totally disconnected and Hausdorff).
See more: bernstein-zelevinsky-induced, §5.3, unnumbered.
See more: clay-harmonic-analysis-trace-formula, §2.1, unnumbered.
Catalogue: nt-def-l-space-locally-compact-totally-disconnected-hausdorff-space. -/
class IsLSpace (X : Type u) [TopologicalSpace X] : Prop where
  /-- `X` is Hausdorff. -/
  t2Space : T2Space X
  /-- The compact open subsets form a basis. -/
  isTopologicalBasis : IsTopologicalBasis {U : Set X | IsCompact U ∧ IsOpen U}

attribute [instance] IsLSpace.t2Space

/-- The presheaf of rings `C^∞ : U ↦ C^∞(U)` of locally constant `ℂ`-valued functions.
See more: bernstein-zelevinsky-induced, §5.10, unnumbered.
See more: ben-zvi-sakellaridis-venkatesh-relative, §1.1.4, unnumbered, prose.
Catalogue: nt-def-l-sheaf-sheaf-of-modules-over-the-locally-constant-function. -/
def locallyConstantPresheaf (X : TopCat.{u}) : (Opens X)ᵒᵖ ⥤ RingCat.{u} where
  obj U := RingCat.of (LocallyConstant U.unop ℂ)
  map {U V} i := RingCat.ofHom (LocallyConstant.comapRingHom (Z := ℂ)
    (⟨fun x => ⟨x.1, leOfHom i.unop x.2⟩, continuous_subtype_val.subtype_mk _⟩ :
      C(V.unop, U.unop)))
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The sheaf of rings `C^∞` of locally constant `ℂ`-valued functions on `X`.
See more: bernstein-zelevinsky-induced, §5.10, unnumbered.
See more: ben-zvi-sakellaridis-venkatesh-relative, §1.1.4, unnumbered, prose.
Catalogue: nt-def-l-sheaf-sheaf-of-modules-over-the-locally-constant-function. -/
def locallyConstantSheaf (X : TopCat.{u}) : Sheaf (Opens.grothendieckTopology X) RingCat.{u} :=
  ⟨locallyConstantPresheaf X, by
    refine (Presheaf.isSheaf_iff_isSheaf_forget _ _ (forget RingCat.{u})).2 ?_
    refine TopCat.Presheaf.isSheaf_of_isSheafUniqueGluing_types _ fun ι U sf hsf => ?_
    change ∀ i, LocallyConstant (U i) ℂ at sf
    have hc : ∀ i j (x : X) (hi : x ∈ U i) (hj : x ∈ U j), sf i ⟨x, hi⟩ = sf j ⟨x, hj⟩ :=
      fun i j x hi hj => congrArg (fun φ : (locallyConstantPresheaf X ⋙ forget RingCat).obj
        (op (U i ⊓ U j)) => (show LocallyConstant ↥(U i ⊓ U j) ℂ from φ) ⟨x, hi, hj⟩) (hsf i j)
    choose idx hidx using fun x : ↥(iSup U) => Opens.mem_iSup.mp x.2
    let f : ↥(iSup U) → ℂ := fun x => sf (idx x) ⟨x.1, hidx x⟩
    have key : ∀ i (x : ↥(iSup U)) (hx : x.1 ∈ U i), f x = sf i ⟨x.1, hx⟩ :=
      fun i x hx => hc _ _ _ _ _
    have hf : IsLocallyConstant f := by
      refine (IsLocallyConstant.iff_exists_open f).2 fun x => ?_
      obtain ⟨V, hV, hxV, hVc⟩ := (sf (idx x)).isLocallyConstant.exists_open ⟨x.1, hidx x⟩
      obtain ⟨W, hW, rfl⟩ := isOpen_induced_iff.1 hV
      refine ⟨Subtype.val ⁻¹' (W ∩ U (idx x)), (hW.inter (U _).isOpen).preimage
        continuous_subtype_val, ⟨hxV, hidx x⟩, fun y hy => ?_⟩
      rw [key (idx x) y hy.2]
      exact hVc ⟨y.1, hy.2⟩ hy.1
    refine ⟨⟨f, hf⟩, fun i => LocallyConstant.ext fun x => key i _ x.2, fun t ht => ?_⟩
    refine LocallyConstant.ext fun x => ?_
    exact congrArg (fun φ : (locallyConstantPresheaf X ⋙ forget RingCat).obj (op (U (idx x))) =>
      (show LocallyConstant ↥(U (idx x)) ℂ from φ) ⟨x.1, hidx x⟩) (ht (idx x))⟩

/-- An l-sheaf on `X`: a sheaf of modules over `C^∞`; `LSheaf X` is the category `Sh(X)`.
See more: bernstein-zelevinsky-induced, §5.10, unnumbered.
See more: ben-zvi-sakellaridis-venkatesh-relative, §1.1.4, unnumbered, prose.
Catalogue: nt-def-l-sheaf-sheaf-of-modules-over-the-locally-constant-function. -/
abbrev LSheaf (X : TopCat.{u}) : Type (u + 1) := SheafOfModules.{u} (locallyConstantSheaf X)

namespace LSheaf

variable {X : TopCat.{u}}

/-- `F(X)`: the global sections of an l-sheaf, a module over `C^∞(X)`.
See more: bernstein-zelevinsky-induced, §5.10, unnumbered.
Catalogue: nt-not-sections-and-compactly-supported-sections-of-an-l-sheaf. -/
abbrev sections (F : LSheaf X) : ModuleCat.{u} ((locallyConstantSheaf X).obj.obj (op ⊤)) :=
  F.val.obj (op ⊤)

/-- `F_c(X)`: the global sections vanishing off a closed compact set, a `C^∞(X)`-submodule.
See more: bernstein-zelevinsky-induced, §5.10, unnumbered.
Catalogue: nt-not-sections-and-compactly-supported-sections-of-an-l-sheaf. -/
def compactSections (F : LSheaf X) :
    Submodule ((locallyConstantSheaf X).obj.obj (op ⊤)) F.sections where
  carrier := {s | ∃ (K : Set X) (hK : IsClosed K), IsCompact K ∧
    F.val.map (homOfLE le_top : (⟨Kᶜ, hK.isOpen_compl⟩ : Opens X) ⟶ ⊤).op s = 0}
  zero_mem' := ⟨∅, isClosed_empty, isCompact_empty, map_zero _⟩
  add_mem' := by
    rintro s t ⟨K, hK, hKc, hs⟩ ⟨L, hL, hLc, ht⟩
    have e : ∀ (V W : Opens X) (hW : W ≤ V) (u : F.sections),
        F.val.map (homOfLE le_top : W ⟶ ⊤).op u =
          F.val.map (homOfLE hW).op (F.val.map (homOfLE le_top : V ⟶ ⊤).op u) :=
      fun V W hW u => F.val.map_comp_apply (homOfLE le_top : V ⟶ ⊤).op (homOfLE hW).op u
    refine ⟨K ∪ L, hK.union hL, hKc.union hLc, ?_⟩
    rw [map_add, e ⟨Kᶜ, hK.isOpen_compl⟩ ⟨(K ∪ L)ᶜ, (hK.union hL).isOpen_compl⟩
      (SetLike.coe_subset_coe.1 (Set.compl_subset_compl.2 Set.subset_union_left)) s,
      e ⟨Lᶜ, hL.isOpen_compl⟩ ⟨(K ∪ L)ᶜ, (hK.union hL).isOpen_compl⟩
      (SetLike.coe_subset_coe.1 (Set.compl_subset_compl.2 Set.subset_union_right)) t, hs, ht]
    exact (congrArg₂ (· + ·) (map_zero _) (map_zero _)).trans (add_zero _)
  smul_mem' := by
    rintro r s ⟨K, hK, hKc, hs⟩
    exact ⟨K, hK, hKc, by rw [PresheafOfModules.map_smul, hs, smul_zero]⟩

/-- The fibre `F_x`: Mathlib's stalk of the underlying sheaf of abelian groups at `x`.
See more: bernstein-zelevinsky-induced, §5.12, unnumbered.
Catalogue: nt-def-stalk-of-a-sheaf. -/
noncomputable abbrev stalk (F : LSheaf X) (x : X) : Ab.{u} :=
  TopCat.Presheaf.stalk F.val.presheaf x

/-- The comorphism `C^∞_X → q_* C^∞_Y`, `f ↦ f ∘ q`, of a continuous map `q : Y → X`.
See more: bernstein-zelevinsky-induced, §5.11, unnumbered.
Catalogue: nt-con-pullback-and-restriction-of-l-sheaves. -/
def locallyConstantComap {Y : TopCat.{u}} (q : Y ⟶ X) : locallyConstantSheaf X ⟶
    ((Opens.map q).sheafPushforwardContinuous RingCat.{u} (Opens.grothendieckTopology X)
      (Opens.grothendieckTopology Y)).obj (locallyConstantSheaf Y) :=
  ⟨{ app := fun U => RingCat.ofHom (LocallyConstant.comapRingHom (Z := ℂ)
        (⟨fun y => ⟨q y.1, y.2⟩, (q.hom.continuous.comp continuous_subtype_val).subtype_mk _⟩ :
          C((Opens.map q).obj U.unop, U.unop)))
     naturality := fun _ _ _ => rfl }⟩

/-- The pullback `q*F` of l-sheaves along a continuous map `q : Y → X`.
See more: bernstein-zelevinsky-induced, §5.11, unnumbered.
Catalogue: nt-con-pullback-and-restriction-of-l-sheaves. -/
noncomputable def pullback {Y : TopCat.{u}} (q : Y ⟶ X) : LSheaf X ⥤ LSheaf Y :=
  haveI : (PresheafOfModules.pushforward.{u} (locallyConstantComap q).hom).IsRightAdjoint :=
    Functor.isRightAdjoint_of_leftAdjointObjIsDefined_eq_top
      (PresheafOfModules.pullbackObjIsDefined_eq_top (F := Opens.map q)
        (R := (locallyConstantSheaf Y).obj) (locallyConstantComap q).hom)
  SheafOfModules.pullback.{u} (locallyConstantComap q)

/-- `res_Z F`: the pullback along the inclusion of a subset `Z ⊆ X`.
See more: bernstein-zelevinsky-induced, §5.11, unnumbered.
Catalogue: nt-con-pullback-and-restriction-of-l-sheaves. -/
noncomputable def res (Z : Set X) : LSheaf X ⥤ LSheaf (TopCat.of Z) :=
  pullback (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩)

end LSheaf

/-- `g⁻¹U`, the preimage of an open set under `x ↦ g • x`.
See more: bernstein-zelevinsky-induced, §5.13, unnumbered.
Catalogue: nt-def-g-sheaves-on-an-l-space-and-the-functors-sec-res. -/
def TopologicalSpace.Opens.smulPreimage {G Y : Type*} [TopologicalSpace Y] [SMul G Y]
    [ContinuousConstSMul G Y] (U : Opens Y) (g : G) : Opens Y :=
  ⟨(g • ·) ⁻¹' U, U.isOpen.preimage (continuous_const_smul g)⟩

/-- Translation `C^∞(U) → C^∞(g⁻¹U)`, `f ↦ f(g • ·)`.
See more: bernstein-zelevinsky-induced, §5.13, unnumbered.
Catalogue: nt-def-g-sheaves-on-an-l-space-and-the-functors-sec-res. -/
def locallyConstantTranslate {G : Type v} {X : TopCat.{u}} [SMul G X] [ContinuousConstSMul G X]
    (g : G) (U : Opens X) : (locallyConstantSheaf X).obj.obj (op U) →+*
      (locallyConstantSheaf X).obj.obj (op (U.smulPreimage g)) :=
  LocallyConstant.comapRingHom (Z := ℂ) (⟨fun x => ⟨g • x.1, x.2⟩,
    ((continuous_const_smul g).comp continuous_subtype_val).subtype_mk _⟩ : C(U.smulPreimage g, U))

/-- A G-sheaf (an object of `Sh(X, G)`) for a continuous action of an l-group `G` on `X`: an
l-sheaf `F` with `C^∞`-semilinear maps `F(U) → F(g⁻¹U)` compatible with restriction, forming an
action, whose induced representation on `F_c(X)` is smooth.
See more: bernstein-zelevinsky-induced, §5.13, unnumbered.
Catalogue: nt-def-g-sheaves-on-an-l-space-and-the-functors-sec-res. -/
structure GSheaf (G : Type v) [Group G] [TopologicalSpace G] (X : TopCat.{u}) [MulAction G X]
    [ContinuousSMul G X] where
  /-- The underlying l-sheaf. -/
  sheaf : LSheaf X
  /-- The action `F(U) → F(g⁻¹U)`. -/
  act (g : G) (U : Opens X) : sheaf.val.obj (op U) →+ sheaf.val.obj (op (U.smulPreimage g))
  act_smul (g : G) (U : Opens X) (f : (locallyConstantSheaf X).obj.obj (op U))
    (s : sheaf.val.obj (op U)) : act g U (f • s) = locallyConstantTranslate g U f • act g U s
  act_res (g : G) {U V : Opens X} (h : V ≤ U) (s : sheaf.val.obj (op U)) :
    act g V (sheaf.val.map (homOfLE h).op s) =
      sheaf.val.map (homOfLE fun x (hx : g • x ∈ V) => h hx).op (act g U s)
  act_one (U : Opens X) (s : sheaf.val.obj (op U)) :
    act 1 U s = sheaf.val.map (eqToHom (congrArg op (Opens.ext (by ext; simp [Opens.smulPreimage])
      : U = U.smulPreimage (1 : G)))) s
  act_mul (g h : G) (U : Opens X) (s : sheaf.val.obj (op U)) :
    act (g * h) U s = sheaf.val.map (eqToHom (congrArg op (Opens.ext (by
      ext; simp [Opens.smulPreimage, mul_smul]) : (U.smulPreimage g).smulPreimage h =
        U.smulPreimage (g * h)))) (act h _ (act g U s))
  /-- The representation on `F_c(X)` is smooth. -/
  smooth : ∀ s ∈ sheaf.compactSections, ∃ K : Subgroup G, IsOpen (K : Set G) ∧ ∀ k ∈ K,
    act k ⊤ s = sheaf.val.map (eqToHom (congrArg op (Opens.ext (by
      ext; simp [Opens.smulPreimage]) : (⊤ : Opens X) = (⊤ : Opens X).smulPreimage k))) s

namespace GSheaf

variable {G : Type v} [Group G] [TopologicalSpace G] {X : TopCat.{u}} [MulAction G X]
  [ContinuousSMul G X]

/-- A morphism of G-sheaves: a morphism of l-sheaves `φ : F → F'` commuting with the actions,
`φ_{g⁻¹U} ∘ act_F g U = act_{F'} g U ∘ φ_U` (a G-equivariant sheaf morphism).
See more: bernstein-zelevinsky-induced, §5.13, unnumbered.
Catalogue: nt-def-g-sheaves-on-an-l-space-and-the-functors-sec-res. -/
@[ext]
structure Hom (F F' : GSheaf G X) where
  /-- The underlying morphism of l-sheaves. -/
  hom : F.sheaf ⟶ F'.sheaf
  comm (g : G) (U : Opens X) (s : F.sheaf.val.obj (op U)) :
    hom.val.app (op (U.smulPreimage g)) (F.act g U s) = F'.act g U (hom.val.app (op U) s)

/-- The category `Sh(X, G)` of G-sheaves, with G-equivariant sheaf morphisms.
See more: bernstein-zelevinsky-induced, §5.13, unnumbered.
Catalogue: nt-def-g-sheaves-on-an-l-space-and-the-functors-sec-res. -/
instance : Category (GSheaf G X) where
  Hom := Hom
  id F := ⟨𝟙 F.sheaf, fun _ _ _ => rfl⟩
  comp φ ψ := ⟨φ.hom ≫ ψ.hom, fun g U s => by
    change ψ.hom.val.app _ (φ.hom.val.app _ _) = _
    rw [φ.comm, ψ.comm]; rfl⟩

end GSheaf

/-- The space `i(L)` of the unnormalised compactly induced representation `i_{{e},1}(σ)`: smooth
`f : G → L` with `f(pg) = σ(p) f(g)` and support compact modulo `P` (the space of `c-Ind_P^G σ`).
See more: bernstein-zelevinsky-induced, §5.14, unnumbered.
See more: casselman-admissible-representations, §2.4, unnumbered.
Catalogue: nt-def-compact-induction. -/
def Subgroup.inducedSpace {G : Type v} [Group G] [TopologicalSpace G] (P : Subgroup G)
    {L : Type w} [AddCommGroup L] [Module ℂ L] (σ : Representation ℂ P L) :
    Submodule ℂ (G → L) where
  carrier := {f | (∀ (p : P) (g : G), f (p * g) = σ p (f g)) ∧
    (∃ K : Subgroup G, IsOpen (K : Set G) ∧ ∀ g, ∀ k ∈ K, f (g * k) = f g) ∧
    ∃ C : Set G, IsCompact C ∧ Function.support f ⊆ (P : Set G) * C}
  zero_mem' := ⟨fun _ _ => by simp, ⟨⊤, isOpen_univ, fun _ _ _ => rfl⟩, ∅, isCompact_empty,
    by simp⟩
  add_mem' := by
    rintro f f' ⟨hf, ⟨K, hK, hfK⟩, C, hC, hfC⟩ ⟨hf', ⟨K', hK', hfK'⟩, C', hC', hfC'⟩
    refine ⟨fun p g => by simp [hf, hf'], ⟨K ⊓ K', hK.inter hK', fun g k hk => by
      simp [hfK g k hk.1, hfK' g k hk.2]⟩, C ∪ C', hC.union hC', ?_⟩
    rw [Set.mul_union]
    exact (Function.support_add _ _).trans (Set.union_subset_union hfC hfC')
  smul_mem' := by
    rintro c f ⟨hf, ⟨K, hK, hfK⟩, C, hC, hfC⟩
    exact ⟨fun p g => by simp [hf], ⟨K, hK, fun g k hk => by simp [hfK g k hk]⟩, C, hC,
      (Function.support_const_smul_subset c f).trans hfC⟩
