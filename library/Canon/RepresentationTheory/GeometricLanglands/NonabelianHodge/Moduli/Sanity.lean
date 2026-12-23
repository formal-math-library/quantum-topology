import Canon.Geometry.Manifold.VectorBundle.Connection.Sanity
import Canon.RT.Witnesses.RepresentationTheory.GeometricLanglands.NonabelianHodge.Moduli
import Canon.RepresentationTheory.GeometricLanglands.NonabelianHodge.Moduli
import Mathlib.AlgebraicGeometry.Limits
import Mathlib.Analysis.Analytic.Composition
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.CategoryTheory.FintypeCat
import Mathlib.CategoryTheory.Limits.Constructions.FiniteProductsOfBinaryProducts
import Mathlib.CategoryTheory.Limits.Constructions.Over.Basic
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.BinaryProducts
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Equalizers
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Terminal
import Mathlib.Topology.Sheaves.SheafOfFunctions

universe u v

open CategoryTheory Limits Opposite TopologicalSpace Bundle Topology

namespace TopCat.LocalSystemOf

variable {C : Type u} [Category.{0} C] {An : Type v} [Category.{0} An] {T : TopCat.{0}}

/-- Restricting along `V ≤ V` is the identity. -/
theorem restrictAt_self (Z : Cᵒᵖ ⥤ T.Sheaf (Type)) {V : Opens T} (h : V ≤ V) :
    restrictAt Z h = 𝟙 _ := by
  ext S s
  exact congrArg (fun f => f s) ((Z.obj S).obj.map_id (op V))

/-- A restriction in terms of the morphism of representing objects it induces. -/
theorem restrictAt_app_homEquiv {D : Type v} [Category.{0} D] {X : Dᵒᵖ ⥤ T.Sheaf (Type)}
    {W V : Opens T} (h : W ≤ V) {Y Y' : D} (e : (sectionsAt X V).RepresentableBy Y)
    (e' : (sectionsAt X W).RepresentableBy Y') {S : D} (φ : S ⟶ Y) :
    (restrictAt X h).app (op S) (e.homEquiv φ) =
      e'.homEquiv
        (φ ≫ e'.homEquiv.symm ((restrictAt X h).app (op Y) (e.homEquiv (𝟙 Y)))) := by
  rw [e'.homEquiv_comp, Equiv.apply_symm_apply, ← NatTrans.naturality_apply, ← e.homEquiv_comp,
    Category.comp_id]

variable [LocallyConnectedSpace T]

section Stalks

/-- The germ at `t ∈ U`, as a natural transformation `Z(U)(·) ⟶ Z_t(·)`. -/
noncomputable def germNat (Z : LocalSystemOf C T) (U : Opens T) (t : T) (ht : t ∈ U) :
    sectionsAt Z.functor U ⟶ Z.stalk t where
  app S := Presheaf.germ ((sheafToPresheaf _ _).obj (Z.functor.obj S)) U t ht
  naturality _ _ f :=
    (Presheaf.stalkFunctor_map_germ U t ht ((sheafToPresheaf _ _).map (Z.functor.map f))).symm

/-- A neighbourhood of a point contains a connected open neighbourhood. -/
theorem exists_isConnected_le {U : Opens T} {t : T} (ht : t ∈ U) :
    ∃ V : Opens T, V ≤ U ∧ t ∈ V ∧ _root_.IsConnected (V : Set T) := by
  obtain ⟨V, ⟨hV, htV, hc⟩, hVU⟩ :=
    (LocallyConnectedSpace.open_connected_basis t).mem_iff.1 (U.isOpen.mem_nhds ht)
  exact ⟨⟨V, hV⟩, hVU, htV, hc⟩

/-- Characterisation (local constancy): every point has a neighbourhood `U` such that for each
connected open `V ⊆ U` the germ maps `Z(V) → Z_x`, `x ∈ V`, are isomorphisms. -/
theorem exists_forall_isIso_germNat (Z : LocalSystemOf C T) (t : T) : ∃ U : Opens T, t ∈ U ∧
    ∀ V : Opens T, V ≤ U → _root_.IsConnected (V : Set T) → ∀ (x : T) (hx : x ∈ V),
      IsIso (germNat Z V x hx) := by
  obtain ⟨U, htU, -, hiso⟩ := Z.isLocallyConstant t
  refine ⟨U, htU, fun V hVU hV x hx => ?_⟩
  have happ : ∀ S, IsIso ((germNat Z V x hx).app S) := fun S => by
    rw [isIso_iff_bijective]
    let F : T.Presheaf (Type) := (sheafToPresheaf _ _).obj (Z.functor.obj S)
    have hres : ∀ (W : Opens T) (h : W ≤ V), _root_.IsConnected (W : Set T) →
        Function.Bijective (F.map (homOfLE h).op) := fun W h hW => by
      have := hiso W V h hVU hW hV
      exact (isIso_iff_bijective ((restrictAt Z.functor h).app S)).1 inferInstance
    refine ⟨fun s s' hs => ?_, fun g => ?_⟩
    · obtain ⟨W, hxW, i, i', e⟩ := Presheaf.germ_eq F x hx hx s s' hs
      obtain ⟨W', hW', hxW', hc⟩ := exists_isConnected_le hxW
      refine (hres W' (hW'.trans i.le) hc).1 ?_
      have key : ∀ (j : W ⟶ V) (s : F.obj (op V)), F.map (homOfLE (hW'.trans j.le)).op s =
          F.map (homOfLE hW').op (F.map j.op s) := fun j s => by
        rw [← Functor.map_comp_apply]
        rfl
      exact (key i s).trans ((congrArg _ e).trans (key i' s').symm)
    · obtain ⟨W, hxW, s, rfl⟩ := Presheaf.exists_germ_eq F g
      obtain ⟨W', hW', hxW', hc⟩ := exists_isConnected_le (U := W ⊓ V) ⟨hxW, hx⟩
      obtain ⟨s', hs'⟩ := (hres W' (hW'.trans inf_le_right) hc).2
        (F.map (homOfLE (hW'.trans inf_le_left)).op s)
      refine ⟨s', ?_⟩
      change Presheaf.germ F V x hx s' = Presheaf.germ F W x hxW s
      rw [← Presheaf.germ_res_apply F (homOfLE (hW'.trans inf_le_right)) x hxW' s', hs',
        Presheaf.germ_res_apply F (homOfLE (hW'.trans inf_le_left)) x hxW' s]
  exact NatIso.isIso_of_isIso_app _

/-- The stalks of a local system of objects of `C` are objects of `C`. -/
theorem stalk_isRepresentable (Z : LocalSystemOf C T) (t : T) : (Z.stalk t).IsRepresentable := by
  obtain ⟨U, htU, hrep, -⟩ := Z.isLocallyConstant t
  obtain ⟨U', htU', hgerm⟩ := exists_forall_isIso_germNat Z t
  obtain ⟨V, hVU, htV, hV⟩ := exists_isConnected_le (U := U ⊓ U') ⟨htU, htU'⟩
  have := hgerm V (hVU.trans inf_le_right) hV t htV
  have := isConnected_iff_connectedSpace.1 hV
  have := hrep V (hVU.trans inf_le_left)
  exact isRepresentable_of_natIso _ (asIso (germNat Z V t htV))

/-- The stalk of `Z^an` at `t` is `(Z_t)^an`: if `Y` represents `Z_t`, then `an(Y)`
represents the stalk of an associated system of `Z` along `an`. -/
theorem stalk_analytification_representableBy {an : C ⥤ An} {Z : LocalSystemOf C T}
    (A : Z.Analytification an) (t : T) {Y : C} (e : (Z.stalk t).RepresentableBy Y) :
    Nonempty ((A.toLocalSystemOf.stalk t).RepresentableBy (an.obj Y)) := by
  obtain ⟨U, htU, hZ⟩ := exists_forall_isIso_germNat Z t
  obtain ⟨U', htU', hA⟩ := exists_forall_isIso_germNat A.toLocalSystemOf t
  obtain ⟨V, hVU, htV, hV⟩ := exists_isConnected_le (U := U ⊓ U') ⟨htU, htU'⟩
  have := hZ V (hVU.trans inf_le_left) hV t htV
  have := hA V (hVU.trans inf_le_right) hV t htV
  exact ⟨(A.repr (V := ⟨V, hV⟩) (e.ofIso (asIso (germNat Z V t htV)).symm)).ofIso
    (asIso (germNat A.toLocalSystemOf V t htV))⟩

end Stalks

section Constant

open RT.Witnesses.RepresentationTheory.GeometricLanglands.NonabelianHodge.Moduli

variable (T)

/-- The *constant local system* with fibre `Y` over a locally connected space `T`, for an object `Y`
of any category: `Z(V)(S)` is the set of locally constant maps `V → Hom(S, Y)`. -/
noncomputable def constantSystem (Y : C) : LocalSystemOf C T where
  functor := constFunctor T Y
  isLocallyConstant _ := ⟨⊤, _root_.trivial,
    fun _ _ h => (reprConnected Y (isConnected_iff_connectedSpace.2 h)).isRepresentable,
    fun _ _ h _ hW hV => isIso_restrict Y h hW hV⟩

/-- The associated local system of the constant system with fibre `Y` is the constant system with
fibre `an(Y)`, for every functor `an`. -/
noncomputable def constantSystemAn (an : C ⥤ An) (Y : C) :
    (constantSystem T Y).Analytification an where
  toLocalSystemOf := constantSystem T (an.obj Y)
  repr {V} _ e := reprAnConnected an V.2 e
  repr_restrict {W V} h _ _ eV eW := sec_ext fun x =>
    (toSec_restrict (Y := an.obj Y) h _ x).trans ((Category.id_comp _).trans
      ((congrArg an.map (comp_reprMor h W.2.nonempty V.2 eV eW)).symm.trans (an.map_comp _ _)))

variable {T}

/-- Test (converse): every object `Y` represents the stalks of the constant system with fibre
`Y`. -/
theorem stalk_representableBy_constantSystem (Y : C) (t : T) :
    Nonempty (((constantSystem T Y).stalk t).RepresentableBy Y) := by
  obtain ⟨U, htU, hU⟩ := exists_forall_isIso_germNat (constantSystem T Y) t
  obtain ⟨V, hVU, htV, hV⟩ := exists_isConnected_le htU
  have := hU V hVU hV t htV
  let e : (sectionsAt (constantSystem T Y).functor V).RepresentableBy Y := reprConnected Y hV
  exact ⟨e.ofIso (asIso (germNat (constantSystem T Y) V t htV))⟩

/-- Over the real line there is a local system of finite sets whose sections over each
connected open are a set with two elements, the constant one. -/
theorem exists_finite_real : ∃ Z : LocalSystemOf FintypeCat.{0} (TopCat.of ℝ),
    ∀ V : Opens (TopCat.of ℝ), _root_.IsConnected (V : Set ℝ) →
      Nonempty ((sectionsAt Z.functor V).RepresentableBy (FintypeCat.of Bool)) :=
  ⟨constantSystem _ _, fun _ hV => ⟨reprConnected _ hV⟩⟩

/-- Sets stand for schemes, and the discrete space on a set for its associated space. This
functor preserves finite products, but not infinite ones. The constant system with fibre `{0, 1}`
over the real line has an associated system. -/
theorem exists_analytification_discrete_real : ∃ Z : LocalSystemOf Type (TopCat.of ℝ),
    (∀ V : Opens (TopCat.of ℝ), _root_.IsConnected (V : Set ℝ) →
      Nonempty ((sectionsAt Z.functor V).RepresentableBy Bool)) ∧
    Nonempty (Z.Analytification TopCat.discrete) :=
  ⟨constantSystem _ _, fun _ hV => ⟨reprConnected _ hV⟩, ⟨constantSystemAn _ _ _⟩⟩

/-- Test (converse, over `ℂ`): every `ℂ`-scheme `Y` is the represented stalk of a local system of
schemes over the complex plane. -/
theorem exists_localSystemOfSchemes_plane_stalk (Y : Over (AlgebraicGeometry.Spec (.of ℂ))) :
    ∃ Z : LocalSystemOfSchemes (TopCat.of ℂ), ∀ t : ℂ, Nonempty ((Z.stalk t).RepresentableBy Y) :=
  ⟨constantSystem _ Y, stalk_representableBy_constantSystem (T := TopCat.of ℂ) Y⟩

/-- The constant local system of complex analytic spaces with fibre the complex line over the
complex plane, in the category of the spaces `ℂⁿ` and their holomorphic maps. -/
noncomputable def constantLinePlane : LocalSystemOfAnalyticSpaces ComplexSpaceC (TopCat.of ℂ) :=
  constantSystem _ ⟨1⟩

/-- The constant local system of complex analytic spaces with fibre the complex line over the
complex plane is the associated system of the constant one with fibre the affine line. -/
noncomputable def constantLinePlaneAn :
    (constantSystem (TopCat.of ℂ) (⟨1⟩ : AffineSpaceC)).Analytification analytifyAffine :=
  constantSystemAn _ analytifyAffine ⟨1⟩

end Constant

/-- The open set `{True}` of the Sierpiński space. -/
def sierpinskiTrue : Opens (TopCat.of Prop) := ⟨{True}, isOpen_singleton_true⟩

/-- The Sierpiński space is connected (it is the closure of the point `True`). -/
theorem isConnected_univ_sierpinski : _root_.IsConnected (Set.univ : Set Prop) := by
  have h : closure ({True} : Set Prop) = Set.univ := by
    refine Set.eq_univ_of_forall fun p => mem_closure_iff_nhds.2 fun s hs => ?_
    by_cases hp : p
    · exact ⟨p, mem_of_mem_nhds hs, eq_true hp⟩
    · have hpF : p = False := eq_false hp
      subst hpF
      rw [nhds_false, Filter.mem_top] at hs
      exact ⟨True, by rw [hs]; exact Set.mem_univ _, rfl⟩
  rw [← h]
  exact isConnected_singleton.closure

/-- Characterisation: over the Sierpiński space every local system has bijective restrictions
`Z(univ)(S) → Z({True})(S)` (both opens are connected, and `univ` is the only neighbourhood of
`False`). -/
theorem restrict_bijective_sierpinski (Z : LocalSystemOf C (TopCat.of Prop)) (S : Cᵒᵖ) :
    Function.Bijective ((restrictAt Z.functor (le_top : sierpinskiTrue ≤ ⊤)).app S) := by
  obtain ⟨U, hU, -, hiso⟩ := Z.isLocallyConstant False
  have hU' : U = ⊤ := by
    have hmem : (U : Set Prop) ∈ (𝓝 False : Filter Prop) := U.isOpen.mem_nhds hU
    rw [nhds_false, Filter.mem_top] at hmem
    exact SetLike.coe_injective (hmem.trans Opens.coe_top.symm)
  subst hU'
  have hV : _root_.IsConnected (((⊤ : Opens (TopCat.of Prop))) : Set Prop) := by
    rw [Opens.coe_top]; exact isConnected_univ_sierpinski
  have := hiso sierpinskiTrue ⊤ le_top le_rfl isConnected_singleton hV
  exact (isIso_iff_bijective _).1 inferInstance

/-- Agreement: along the identity functor, every local system is an analytification of itself. -/
theorem nonempty_analytification_id (Z : LocalSystemOf C T) :
    Nonempty (Z.Analytification (𝟭 C)) :=
  ⟨{ toLocalSystemOf := Z
     repr := fun e => e
     repr_restrict := by intros; exact (Equiv.apply_symm_apply _ _).symm }⟩

/-- Characterisation: along an analytification, a restriction `Z(V) → Z(W)` between connected opens
that is an isomorphism gives an isomorphism `Z^an(V) → Z^an(W)`. -/
theorem isIso_restrictAt_analytification {an : C ⥤ An} {Z : LocalSystemOf C T}
    (A : Z.Analytification an) {W V : ComplementaryLemmas.ConnectedOpens T} (h : W.1 ≤ V.1) {Y Y' : C}
    (eV : (sectionsAt Z.functor V.1).RepresentableBy Y)
    (eW : (sectionsAt Z.functor W.1).RepresentableBy Y') [IsIso (restrictAt Z.functor h)] :
    IsIso (restrictAt A.toLocalSystemOf.functor h) := by
  obtain ⟨g, hg⟩ : ∃ g, g = eW.homEquiv.symm
      ((restrictAt Z.functor h).app (op Y) (eV.homEquiv (𝟙 Y))) := ⟨_, rfl⟩
  have hgiso : IsIso g := by
    refine isIso_of_yoneda_map_bijective g fun S => ?_
    have hb := (isIso_iff_bijective ((restrictAt Z.functor h).app (op S))).1 inferInstance
    have hb' : Function.Bijective
        (eW.homEquiv.symm ∘ ((restrictAt Z.functor h).app (op S)) ∘ eV.homEquiv) :=
      eW.homEquiv.symm.bijective.comp (hb.comp eV.homEquiv.bijective)
    convert hb' using 1
    funext φ
    simp only [Function.comp_apply]
    rw [restrictAt_app_homEquiv h eV eW φ, Equiv.symm_apply_apply, hg]
  have key : ∀ (S : An) (ψ : S ⟶ an.obj Y),
      (restrictAt A.toLocalSystemOf.functor h).app (op S) ((A.repr eV).homEquiv ψ) =
        (A.repr eW).homEquiv (ψ ≫ an.map g) := by
    intro S ψ
    rw [restrictAt_app_homEquiv h (A.repr eV) (A.repr eW) ψ, A.repr_restrict h eV eW,
      Equiv.symm_apply_apply, hg]
  have happ : ∀ S : Anᵒᵖ, IsIso ((restrictAt A.toLocalSystemOf.functor h).app S) := by
    rintro ⟨S⟩
    rw [isIso_iff_bijective]
    have hfun : ⇑((restrictAt A.toLocalSystemOf.functor h).app (op S)) =
        (A.repr eW).homEquiv ∘ (fun ψ => ψ ≫ an.map g) ∘ (A.repr eV).homEquiv.symm := by
      funext x
      simp only [Function.comp_apply]
      rw [← key, Equiv.apply_symm_apply]
    rw [hfun]
    refine (A.repr eW).homEquiv.bijective.comp
      (Function.Bijective.comp ?_ (A.repr eV).homEquiv.symm.bijective)
    exact ⟨fun a b hab => by
        simpa only [Category.assoc, IsIso.hom_inv_id, Category.comp_id] using
          congrArg (· ≫ inv (an.map g)) hab,
      fun b => ⟨b ≫ inv (an.map g), by
        simp only [Category.assoc, IsIso.inv_hom_id, Category.comp_id]⟩⟩
  exact NatIso.isIso_of_isIso_app _

/-- The degenerate local system of `ℂ`-schemes over the empty space (its condition is
vacuous; every `Z(V)(S)` is a point). -/
noncomputable def emptyLocalSystem :
    LocalSystemOf (Over (AlgebraicGeometry.Spec (.of ℂ))) (TopCat.of PEmpty) where
  functor := (Functor.const _).obj (sheafToTop (X := TopCat.of PEmpty) (TopCat.of PUnit))
  isLocallyConstant t := isEmptyElim t

/-- Degenerate case: along the identity functor, the local system over the empty space is its
own analytification. -/
noncomputable def analytificationIdEmpty :
    Analytification (𝟭 (Over (AlgebraicGeometry.Spec (.of ℂ)))) emptyLocalSystem where
  toLocalSystemOf := emptyLocalSystem
  repr e := e
  repr_restrict := by intros; exact (Equiv.apply_symm_apply _ _).symm

/-- The affine line `𝔸¹_ℂ = Spec ℂ[X]` as a `ℂ`-scheme. -/
noncomputable def affineLineC : Over (AlgebraicGeometry.Spec (.of ℂ)) :=
  Over.mk (AlgebraicGeometry.Spec.map (CommRingCat.ofHom (algebraMap ℂ (Polynomial ℂ))))

/-- The base `B` of a morphism of schemes `X ⟶ B`. -/
abbrev baseOf {X B : AlgebraicGeometry.Scheme} (_ : X ⟶ B) : AlgebraicGeometry.Scheme := B

/-- Characterisation (over `ℂ`): for every local system of schemes `Z` and every representation
of some `Z(V)` by `Y`, the global sections of the base of `Y` form an algebraically closed field:
a field in which every nonconstant polynomial has a root. The statement does not name the base
`Spec ℂ`; over `Spec ℤ` it is false (`ℤ` is not a field, `X² + 1` has no root). -/
theorem isField_and_exists_root_of_representableBy (Z : LocalSystemOfSchemes T) (V : Opens T)
    {Y} (_ : (sectionsAt Z.functor V).RepresentableBy Y) :
    IsField ((baseOf Y.hom).presheaf.obj (op ⊤)) ∧
      ∀ p : Polynomial ((baseOf Y.hom).presheaf.obj (op ⊤)), p.degree ≠ 0 → ∃ x, p.IsRoot x := by
  let e : (baseOf Y.hom).presheaf.obj (op ⊤) ≃+* ℂ :=
    (AlgebraicGeometry.Scheme.ΓSpecIso (.of ℂ)).commRingCatIsoToRingEquiv
  refine ⟨e.toMulEquiv.isField (Field.toIsField ℂ), fun p hp => ?_⟩
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_root (p.map e.toRingHom)
    ((Polynomial.degree_map_eq_of_injective (f := e.toRingHom) e.injective p).trans_ne hp)
  refine ⟨e.symm z, e.injective ?_⟩
  have h := Polynomial.eval_map_apply (p := p) (f := e.toRingHom) (e.symm z)
  rw [RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, RingEquiv.apply_symm_apply] at h
  rw [map_zero, ← h]
  exact hz

section PseudoCircle

/-- The points of the pseudo-circle: `a`, `b` open, `c`, `d` closed. -/
inductive PseudoCircle
  | a | b | c | d
  deriving DecidableEq

namespace PseudoCircle

instance : Finite PseudoCircle :=
  Finite.of_surjective ![a, b, c, d] fun x => by
    cases x
    exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩, ⟨3, rfl⟩]

/-- The topology of the pseudo-circle; the minimal open neighbourhoods are `{a}`, `{b}`,
`{a, b, c}` and `{a, b, d}`. -/
instance : TopologicalSpace PseudoCircle where
  IsOpen s := (c ∈ s → a ∈ s ∧ b ∈ s) ∧ (d ∈ s → a ∈ s ∧ b ∈ s)
  isOpen_univ := ⟨fun _ => ⟨True.intro, True.intro⟩, fun _ => ⟨True.intro, True.intro⟩⟩
  isOpen_inter _ _ hs ht :=
    ⟨fun h => ⟨⟨(hs.1 h.1).1, (ht.1 h.2).1⟩, ⟨(hs.1 h.1).2, (ht.1 h.2).2⟩⟩,
      fun h => ⟨⟨(hs.2 h.1).1, (ht.2 h.2).1⟩, ⟨(hs.2 h.1).2, (ht.2 h.2).2⟩⟩⟩
  isOpen_sUnion _ hS :=
    ⟨fun ⟨s, hs, h⟩ => ⟨⟨s, hs, ((hS s hs).1 h).1⟩, ⟨s, hs, ((hS s hs).1 h).2⟩⟩,
      fun ⟨s, hs, h⟩ => ⟨⟨s, hs, ((hS s hs).2 h).1⟩, ⟨s, hs, ((hS s hs).2 h).2⟩⟩⟩

theorem isOpen_iff {s : Set PseudoCircle} :
    IsOpen s ↔ (c ∈ s → a ∈ s ∧ b ∈ s) ∧ (d ∈ s → a ∈ s ∧ b ∈ s) :=
  Iff.rfl

/-- The specialisations `c, d ⤳ a, b` (the edges of the pseudo-circle). -/
def Edge : PseudoCircle → PseudoCircle → Prop
  | c, a | c, b | d, a | d, b => True
  | _, _ => False

/-- An open set containing the source of an edge contains its target. -/
theorem mem_of_edge {V : Opens (TopCat.of PseudoCircle)} {p q : PseudoCircle} (he : Edge p q)
    (hp : p ∈ V) : q ∈ V := by
  have hV := isOpen_iff.1 V.isOpen
  have hp' : p ∈ (V : Set PseudoCircle) := hp
  show q ∈ (V : Set PseudoCircle)
  cases p <;> cases q <;> try exact absurd he id
  all_goals first
    | exact (hV.1 hp').1
    | exact (hV.1 hp').2
    | exact (hV.2 hp').1
    | exact (hV.2 hp').2

end PseudoCircle

open PseudoCircle

variable (Y : C) (φ : Y ≅ Y)

/-- The transition isomorphisms: `φ` along the edge `d ⤳ b`, the identity otherwise. -/
def transition : PseudoCircle → PseudoCircle → (Y ≅ Y)
  | d, b => φ
  | _, _ => Iso.refl Y

theorem transition_self (p : PseudoCircle) : transition Y φ p p = Iso.refl Y := by
  cases p <;> rfl

/-- The sections of the twisted system: maps `V → Hom(S, Y)` with
`f q = f p ≫ ρ(p, q)` along every edge `p ⤳ q` in `V`. -/
def twistPred (S : C) : TopCat.LocalPredicate (fun _ : TopCat.of PseudoCircle => S ⟶ Y) where
  pred {V} f := ∀ p q : V, Edge p.1 q.1 → f q = f p ≫ (transition Y φ p.1 q.1).hom
  res i f hf p q he := hf ⟨p.1, i.le p.2⟩ ⟨q.1, i.le q.2⟩ he
  locality {V} f hf p q he := by
    obtain ⟨W, hpW, i, h⟩ := hf p
    exact h ⟨p.1, hpW⟩ ⟨q.1, mem_of_edge he hpW⟩ he

/-- The functor `S ↦ (V ↦ pseudoCircleTwisted sections)`. -/
noncomputable def pseudoCircleTwistFunctor : Cᵒᵖ ⥤ (TopCat.of PseudoCircle).Sheaf (Type) where
  obj S := subsheafToTypes (twistPred Y φ S.unop)
  map g := ObjectProperty.homMk
    { app := fun _ => ↾fun s => ⟨fun x => g.unop ≫ s.1 x, fun p q he =>
        (congrArg (g.unop ≫ ·) (s.2 p q he)).trans (Category.assoc _ _ _).symm⟩ }

theorem PseudoCircle.edge_a {p q : PseudoCircle} (he : Edge p q) : Edge p a := by
  cases p <;> cases q <;> first | exact absurd he id | exact True.intro

theorem PseudoCircle.edge_of_not_edge {p x : PseudoCircle} (hp : Edge p a) (hx : ¬ Edge x a) :
    Edge p x := by
  cases p <;> cases x <;> first | exact absurd hp id | exact True.intro | exact absurd True.intro hx

/-- On an open `V` whose only closed point is `p`, `Z(V)` is represented by `Y` through
the value at `p`. -/
def reprClosed {V : Opens (TopCat.of PseudoCircle)} {p : PseudoCircle} (hpa : Edge p a)
    (hp : p ∈ V) (hV : ∀ x : V, Edge x.1 a → x.1 = p) :
    (sectionsAt (pseudoCircleTwistFunctor Y φ) V).RepresentableBy Y where
  homEquiv {S} :=
    { toFun g := ⟨fun x => g ≫ (transition Y φ p x.1).hom, fun u w he => by
        obtain ⟨u, hu⟩ := u
        obtain rfl : u = p := hV ⟨u, hu⟩ (edge_a he)
        simp only [transition_self, Iso.refl_hom, Category.comp_id]⟩
      invFun s := s.1 ⟨p, hp⟩
      left_inv g := by simp only [transition_self, Iso.refl_hom, Category.comp_id]
      right_inv s := Subtype.ext <| funext fun x => by
        obtain ⟨x, hx⟩ := x
        by_cases hxp : x = p
        · subst hxp
          simp only [transition_self, Iso.refl_hom, Category.comp_id]
        · have hxa : ¬ Edge x a := fun h => hxp (hV ⟨x, hx⟩ h)
          exact (s.2 ⟨p, hp⟩ ⟨x, hx⟩ (edge_of_not_edge hpa hxa)).symm }
  homEquiv_comp _ _ := Subtype.ext <| funext fun _ => Category.assoc _ _ _

theorem reprClosed_restrict {W V : Opens (TopCat.of PseudoCircle)} (h : W ≤ V) {p : PseudoCircle}
    (hpa : Edge p a) (hpW : p ∈ W) (hV : ∀ x : V, Edge x.1 a → x.1 = p) {S : C}
    (g : S ⟶ Y) :
    (restrictAt (pseudoCircleTwistFunctor Y φ) h).app (op S)
        ((reprClosed Y φ hpa (h hpW) hV).homEquiv g) =
      (reprClosed Y φ hpa hpW fun x hx => hV ⟨x.1, h x.2⟩ hx).homEquiv g :=
  rfl

/-- On an open `V` without closed points, `Z(V)` is represented by the product of copies
of `Y` indexed by the points of `V`. -/
noncomputable def reprOpen [HasFiniteProducts C] {V : Opens (TopCat.of PseudoCircle)}
    (hV : ∀ x : V, ¬ Edge x.1 a) :
    (sectionsAt (pseudoCircleTwistFunctor Y φ) V).RepresentableBy (∏ᶜ fun _ : V => Y) where
  homEquiv {S} :=
    { toFun g := ⟨fun x => g ≫ Pi.π _ x, fun u _ he => absurd (edge_a he) (hV u)⟩
      invFun s := Pi.lift s.1
      left_inv g := Pi.hom_ext _ _ fun x => by simp only [Pi.lift_π]
      right_inv s := Subtype.ext <| funext fun x => by simp only [Pi.lift_π] }
  homEquiv_comp _ _ := Subtype.ext <| funext fun _ => Category.assoc _ _ _

/-- A preconnected set of the pseudo-circle without closed points has at most one point
(`{a}` and `{b}` are open). -/
theorem PseudoCircle.eq_of_isPreconnected {s : Set PseudoCircle} (hs : IsPreconnected s)
    (h : ∀ x ∈ s, ¬ Edge x a) {x y : PseudoCircle} (hx : x ∈ s) (hy : y ∈ s) : x = y := by
  have key : a ∈ s → b ∈ s → False := fun ha hb => by
    obtain ⟨z, -, hza, hzb⟩ := hs {a} {b}
      (isOpen_iff.2 ⟨fun h => absurd h (by simp), fun h => absurd h (by simp)⟩)
      (isOpen_iff.2 ⟨fun h => absurd h (by simp), fun h => absurd h (by simp)⟩)
      (fun z hz => by
        have := h z hz
        cases z <;> first | exact absurd True.intro this | simp)
      ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
    rw [Set.mem_singleton_iff] at hza hzb
    exact absurd (hza.symm.trans hzb) (by decide)
  have hx' := h x hx
  have hy' := h y hy
  cases x <;> cases y
  all_goals first
    | rfl
    | exact absurd True.intro hx'
    | exact absurd True.intro hy'
    | exact (key hx hy).elim
    | exact (key hy hx).elim

/-- The restriction `Z(V) → Z(W)` between connected opens whose only closed point is
`p` is an isomorphism. -/
theorem isIso_restrict_twist {W V : Opens (TopCat.of PseudoCircle)} (h : W ≤ V) {p : PseudoCircle}
    (hpa : Edge p a) (hV : ∀ x : V, Edge x.1 a → x.1 = p)
    (hW : _root_.IsConnected (W : Set PseudoCircle))
    (hVc : _root_.IsConnected (V : Set PseudoCircle)) :
    IsIso (restrictAt (pseudoCircleTwistFunctor Y φ) h) := by
  by_cases hpV : p ∈ V
  · have happ : ∀ S : Cᵒᵖ, IsIso ((restrictAt (pseudoCircleTwistFunctor Y φ) h).app S) := by
      rintro ⟨S⟩
      rw [isIso_iff_bijective]
      let eV := reprClosed Y φ hpa hpV hV
      by_cases hpW : p ∈ W
      · let eW := reprClosed Y φ hpa hpW fun x hx => hV ⟨x.1, h x.2⟩ hx
        have hfun : ⇑((restrictAt (pseudoCircleTwistFunctor Y φ) h).app (op S)) =
            eW.homEquiv ∘ eV.homEquiv.symm := by
          funext s
          obtain ⟨g, rfl⟩ := eV.homEquiv.surjective s
          simp only [Function.comp_apply, Equiv.symm_apply_apply]
          exact reprClosed_restrict Y φ h hpa hpW hV g
        rw [hfun]
        exact eW.homEquiv.bijective.comp eV.homEquiv.symm.bijective
      · obtain ⟨w, hw⟩ := hW.nonempty
        have hWo : ∀ x ∈ (W : Set PseudoCircle), ¬ Edge x a := fun x hx he =>
          hpW (hV ⟨x, h hx⟩ he ▸ hx)
        refine ⟨fun s s' hss' => ?_, fun t => ?_⟩
        · obtain ⟨g, rfl⟩ := eV.homEquiv.surjective s
          obtain ⟨g', rfl⟩ := eV.homEquiv.surjective s'
          have hg : g ≫ (transition Y φ p w).hom = g' ≫ (transition Y φ p w).hom :=
            congrArg (fun u => u.1 ⟨w, hw⟩) hss'
          rw [cancel_mono] at hg
          rw [hg]
        · refine ⟨eV.homEquiv (t.1 ⟨w, hw⟩ ≫ (transition Y φ p w).inv),
            Subtype.ext (funext fun x => ?_)⟩
          obtain ⟨x, hx⟩ := x
          obtain rfl : x = w := eq_of_isPreconnected hW.isPreconnected hWo hx hw
          show (t.1 ⟨x, hw⟩ ≫ (transition Y φ p x).inv) ≫ (transition Y φ p x).hom =
            t.1 ⟨x, hx⟩
          rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    exact NatIso.isIso_of_isIso_app _
  · have hVo : ∀ x ∈ (V : Set PseudoCircle), ¬ Edge x a := fun x hx he =>
      hpV (hV ⟨x, hx⟩ he ▸ hx)
    obtain ⟨w, hw⟩ := hW.nonempty
    have hWV : W = V := le_antisymm h fun x hx =>
      (eq_of_isPreconnected hVc.isPreconnected hVo (h hw) hx) ▸ hw
    subst hWV
    rw [restrictAt_self]
    infer_instance

/-- The closed point assigned to a point of the pseudo-circle (`d` for `d`, else `c`). -/
def PseudoCircle.closedOf : PseudoCircle → PseudoCircle
  | d => d
  | _ => c

theorem PseudoCircle.edge_closedOf (t : PseudoCircle) : Edge (closedOf t) a := by
  cases t <;> exact True.intro

/-- The neighbourhood `{a, b, closedOf t}` of `t`, whose only closed point is
`closedOf t`. -/
def PseudoCircle.nbhd (t : PseudoCircle) : Opens (TopCat.of PseudoCircle) :=
  ⟨{x | Edge x a → x = closedOf t},
    isOpen_iff.2 ⟨fun _ => ⟨fun h => absurd h id, fun h => absurd h id⟩,
      fun _ => ⟨fun h => absurd h id, fun h => absurd h id⟩⟩⟩

theorem PseudoCircle.mem_nbhd (t : PseudoCircle) : t ∈ nbhd t := by
  cases t <;> first | exact fun h => absurd h id | exact fun _ => rfl

/-- The *twisted local system* over the pseudo-circle with fibre `Y` and monodromy `φ`:
`Z(V)(S)` is the set of maps `f : V → Hom(S, Y)` with `f(q) = f(p) ≫ ρ(p, q)` along each
specialisation `p ⤳ q` in `V`, where `ρ(d, b) = φ` and `ρ = 𝟙` otherwise. On `{a, b, c}` and
on `{a, b, d}` it is constant (represented by `Y`), but going round the circle
`a ← c → b ← d → a` composes to `φ`. -/
noncomputable def pseudoCircleTwisted [HasFiniteProducts C] :
    LocalSystemOf C (TopCat.of PseudoCircle) where
  functor := pseudoCircleTwistFunctor Y φ
  isLocallyConstant t := by
    refine ⟨nbhd t, mem_nbhd t, fun V hVU => ?_, fun W V h hVU hW hV =>
      isIso_restrict_twist Y φ h (edge_closedOf t) (fun x hx => hVU x.2 hx) hW hV⟩
    by_cases hp : closedOf t ∈ V
    · exact (reprClosed Y φ (edge_closedOf t) hp fun x hx => hVU x.2 hx).isRepresentable
    · exact (reprOpen Y φ (V := V) fun x hx => hp (hVU x.2 hx ▸ x.2)).isRepresentable

/-- Characterisation (monodromy): a map `g : S ⟶ Y` is the value at `a` of a global section of
the twisted local system iff it is invariant under the monodromy, `g ≫ φ = g`. -/
theorem exists_twisted_global_section_iff [HasFiniteProducts C] {S : C} (g : S ⟶ Y) :
    (∃ s : (sectionsAt (pseudoCircleTwisted Y φ).functor ⊤).obj (op S),
      s.1 ⟨a, True.intro⟩ = g) ↔
      g ≫ φ.hom = g := by
  constructor
  · rintro ⟨s, rfl⟩
    have hca := s.2 ⟨c, True.intro⟩ ⟨a, True.intro⟩ True.intro
    have hcb := s.2 ⟨c, True.intro⟩ ⟨b, True.intro⟩ True.intro
    have hda := s.2 ⟨d, True.intro⟩ ⟨a, True.intro⟩ True.intro
    have hdb := s.2 ⟨d, True.intro⟩ ⟨b, True.intro⟩ True.intro
    simp only [transition, Iso.refl_hom, Category.comp_id] at hca hcb hda hdb
    rw [hda, ← hdb, hcb, ← hca, hda]
  · intro hg
    refine ⟨⟨fun _ => g, fun p q he => ?_⟩, rfl⟩
    obtain ⟨p, -⟩ := p
    obtain ⟨q, -⟩ := q
    cases p <;> cases q
    all_goals first
      | exact absurd he id
      | exact hg.symm
      | exact (Category.comp_id g).symm

/-- The `ℂ`-algebra automorphism `X ↦ -X` of `ℂ[X]`, in `CommRingCat`. -/
noncomputable def negXIso : CommRingCat.of (Polynomial ℂ) ≅ CommRingCat.of (Polynomial ℂ) :=
  (Polynomial.algEquivAevalNegX (R := ℂ)).toRingEquiv.toCommRingCatIso

open AlgebraicGeometry in
/-- The automorphism `x ↦ -x` of `𝔸¹_ℂ`, `Spec` of `X ↦ -X` on `ℂ[X]`. -/
noncomputable def negAffineLineC : affineLineC ≅ affineLineC :=
  Over.isoMk (Scheme.Spec.mapIso negXIso.op)
    (by
      change Spec.map _ ≫ Spec.map _ = Spec.map _
      rw [← Spec.map_comp]
      congr 1
      exact CommRingCat.hom_ext (RingHom.ext fun z =>
        (Polynomial.algEquivAevalNegX (R := ℂ)).commutes z))

open AlgebraicGeometry in
/-- The automorphism `x ↦ -x` of `𝔸¹_ℂ` is not the identity. -/
theorem negAffineLineC_hom_ne_id : negAffineLineC.hom ≠ 𝟙 affineLineC := by
  intro h
  have h1 : Spec.map negXIso.hom = 𝟙 _ := by
    change negAffineLineC.hom.left = _
    rw [h]
    rfl
  rw [← Spec.map_id] at h1
  have h2 := congrArg (fun f => f.hom Polynomial.X) (Spec.map_injective h1)
  simp only [negXIso, RingEquiv.toCommRingCatIso_hom, AlgEquiv.toRingEquiv_toRingHom,
    ConcreteCategory.hom_ofHom, RingHom.coe_coe, Polynomial.algEquivAevalNegX_apply,
    Polynomial.aeval_X, CommRingCat.hom_id, RingHom.id_apply] at h2
  have h3 := congrArg (fun p => p.coeff 1) h2
  simp only [Polynomial.coeff_neg, Polynomial.coeff_X_one] at h3
  norm_num at h3

/-- The *twisted local system of schemes* over the pseudo-circle `{a, b, c, d}` (a finite model
of `S¹`, not simply connected) with fibre `𝔸¹_ℂ` and monodromy `x ↦ -x`: constant on
`{a, b, c}` and on `{a, b, d}`, with transition `x ↦ -x` from `{a, b, d}` to `{b}`. Simpson's
local system of schemes (simpson-moduli-ii §6, p. 12) with nontrivial monodromy. -/
noncomputable def twistedA1PseudoCircle :
    LocalSystemOf (Over (AlgebraicGeometry.Spec (.of ℂ))) (TopCat.of PseudoCircle) :=
  pseudoCircleTwisted affineLineC negAffineLineC

/-- Non-instance (nontrivial monodromy): the identity of `𝔸¹_ℂ`, the universal section of
`twistedA1PseudoCircle` over `{a}`, is not the value at `a` of a global section, since going
round the circle multiplies it by `-1`. -/
theorem not_exists_twistedA1PseudoCircle_global_section :
    ¬ ∃ s : (sectionsAt twistedA1PseudoCircle.functor ⊤).obj (op affineLineC),
      s.1 ⟨a, True.intro⟩ = 𝟙 affineLineC := fun h =>
  negAffineLineC_hom_ne_id ((Category.id_comp _).symm.trans
    ((exists_twisted_global_section_iff affineLineC negAffineLineC _).1 h))

end PseudoCircle

noncomputable section Analytify

open PseudoCircle

/-- A section `u` of `F` over `X` is *universal* if every section over `S` is the
pull-back of `u` along a unique `S ⟶ X`. -/
def IsUniversal {F : Anᵒᵖ ⥤ Type} {X : An} (u : F.obj (op X)) : Prop :=
  ∀ S : An, Function.Bijective fun ψ : S ⟶ X => F.map ψ.op u

/-- The universal section of a representation is universal. -/
theorem isUniversal_homEquiv_id {F : Anᵒᵖ ⥤ Type} {X : An} (e : F.RepresentableBy X) :
    IsUniversal (e.homEquiv (𝟙 X)) := fun S => by
  convert e.homEquiv.bijective using 1
  funext ψ
  rw [← e.homEquiv_comp, Category.comp_id]

/-- The pull-back of a universal section along an isomorphism is universal. -/
theorem IsUniversal.map_of_isIso {F : Anᵒᵖ ⥤ Type} {X X' : An} {u : F.obj (op X)}
    (hu : IsUniversal u) (i : X' ⟶ X) [IsIso i] : IsUniversal (F.map i.op u) := fun S => by
  have hb : Function.Bijective fun ψ : S ⟶ X' => ψ ≫ i :=
    ⟨fun a b h => by simpa using congrArg (· ≫ inv i) h,
      fun b => ⟨b ≫ inv i, by simp⟩⟩
  convert (hu S).comp hb using 1
  funext ψ
  simp only [Function.comp_apply, op_comp, Functor.map_comp_apply]

/-- The representation given by a universal section. -/
def reprOfUniversal {F : Anᵒᵖ ⥤ Type} {X : An} (u : F.obj (op X))
    (hu : IsUniversal u) : F.RepresentableBy X where
  homEquiv {S} := Equiv.ofBijective _ (hu S)
  homEquiv_comp f g := by
    simp only [Equiv.ofBijective_apply, op_comp, Functor.map_comp_apply]

theorem reprOfUniversal_homEquiv_id {F : Anᵒᵖ ⥤ Type} {X : An} (u : F.obj (op X))
    (hu : IsUniversal u) : (reprOfUniversal u hu).homEquiv (𝟙 X) = u := by
  change F.map (𝟙 X).op u = u
  rw [op_id, F.map_id]
  rfl

variable (an : C ⥤ An) (Y : C) (φ : Y ≅ Y)

/-- The transitions of the twisted system with fibre `an(Y)` and monodromy `an(φ)` are
`an` of those with fibre `Y` and monodromy `φ`. -/
theorem transition_hom_mapIso (p q : PseudoCircle) :
    (transition (an.obj Y) (an.mapIso φ) p q).hom = an.map (transition Y φ p q).hom := by
  cases p <;> cases q <;> simp [transition]

/-- `an` applied pointwise, from sections of the twisted system with fibre `Y` over `S`
to sections of the one with fibre `an(Y)` over `an(S)`. -/
def anSec {V : Opens (TopCat.of PseudoCircle)} {S : C}
    (s : (sectionsAt (pseudoCircleTwistFunctor Y φ) V).obj (op S)) :
    (sectionsAt (pseudoCircleTwistFunctor (an.obj Y) (an.mapIso φ)) V).obj (op (an.obj S)) :=
  ⟨fun x => an.map (s.1 x), fun p q he =>
    (congrArg an.map (s.2 p q he)).trans ((an.map_comp _ _).trans
      (congrArg (an.map (s.1 p) ≫ ·) (transition_hom_mapIso an Y φ p.1 q.1).symm))⟩

theorem anSec_map {V : Opens (TopCat.of PseudoCircle)} {S S' : C} (g : S' ⟶ S)
    (s : (sectionsAt (pseudoCircleTwistFunctor Y φ) V).obj (op S)) :
    anSec an Y φ ((sectionsAt (pseudoCircleTwistFunctor Y φ) V).map g.op s) =
      (sectionsAt (pseudoCircleTwistFunctor (an.obj Y) (an.mapIso φ)) V).map (an.map g).op
        (anSec an Y φ s) :=
  Subtype.ext (funext fun _ => an.map_comp _ _)

theorem anSec_restrict {W V : Opens (TopCat.of PseudoCircle)} (h : W ≤ V) {S : C}
    (s : (sectionsAt (pseudoCircleTwistFunctor Y φ) V).obj (op S)) :
    anSec an Y φ ((restrictAt (pseudoCircleTwistFunctor Y φ) h).app (op S) s) =
      (restrictAt (pseudoCircleTwistFunctor (an.obj Y) (an.mapIso φ)) h).app (op (an.obj S))
        (anSec an Y φ s) :=
  rfl

/-- If `anSec` of the universal section of one representation of `Z(V)` is universal,
then so is `anSec` of the universal section of any other. -/
theorem isUniversal_anSec_of {V : Opens (TopCat.of PseudoCircle)} {Y₀ Y' : C}
    (e₀ : (sectionsAt (pseudoCircleTwistFunctor Y φ) V).RepresentableBy Y₀)
    (h₀ : IsUniversal (anSec an Y φ (e₀.homEquiv (𝟙 Y₀))))
    (e : (sectionsAt (pseudoCircleTwistFunctor Y φ) V).RepresentableBy Y') :
    IsUniversal (anSec an Y φ (e.homEquiv (𝟙 Y'))) := by
  obtain ⟨m, hm⟩ : ∃ m, e₀.homEquiv m = e.homEquiv (𝟙 Y') := ⟨_, Equiv.apply_symm_apply _ _⟩
  have hmi : IsIso m := by
    refine isIso_of_yoneda_map_bijective m fun S => ?_
    convert e₀.homEquiv.symm.bijective.comp e.homEquiv.bijective using 1
    funext ψ
    simp only [Function.comp_apply]
    rw [Equiv.eq_symm_apply, e₀.homEquiv_comp, hm, ← e.homEquiv_comp, Category.comp_id]
  have hu : e.homEquiv (𝟙 Y') =
      (sectionsAt (pseudoCircleTwistFunctor Y φ) V).map m.op (e₀.homEquiv (𝟙 Y₀)) := by
    rw [← hm, ← e₀.homEquiv_comp, Category.comp_id]
  rw [hu, anSec_map]
  exact h₀.map_of_isIso (an.map m)

/-- On an open `V` whose only closed point is `p`, `anSec` of the universal section of
`reprClosed` is universal (it is the universal section of `reprClosed` for `an(Y)`). -/
theorem isUniversal_anSec_reprClosed {V : Opens (TopCat.of PseudoCircle)} {p : PseudoCircle}
    (hpa : Edge p a) (hp : p ∈ V) (hV : ∀ x : V, Edge x.1 a → x.1 = p) :
    IsUniversal (anSec an Y φ ((reprClosed Y φ hpa hp hV).homEquiv (𝟙 Y))) := by
  have h : anSec an Y φ ((reprClosed Y φ hpa hp hV).homEquiv (𝟙 Y)) =
      (reprClosed (an.obj Y) (an.mapIso φ) hpa hp hV).homEquiv (𝟙 (an.obj Y)) :=
    Subtype.ext (funext fun x => by
      change an.map (𝟙 Y ≫ (transition Y φ p x.1).hom) =
        𝟙 (an.obj Y) ≫ (transition (an.obj Y) (an.mapIso φ) p x.1).hom
      rw [transition_hom_mapIso, Category.id_comp, Category.id_comp])
  rw [h]
  exact isUniversal_homEquiv_id _

/-- On an open `V` without closed points, `anSec` of the universal section of `reprOpen`
is universal, since `an` preserves the product `∏_V Y`. -/
theorem isUniversal_anSec_reprOpen [HasFiniteProducts C] [HasFiniteProducts An]
    [PreservesFiniteProducts an] {V : Opens (TopCat.of PseudoCircle)}
    (hV : ∀ x : V, ¬ Edge x.1 a) :
    IsUniversal (anSec an Y φ ((reprOpen Y φ hV).homEquiv (𝟙 _))) := by
  have h : anSec an Y φ ((reprOpen Y φ hV).homEquiv (𝟙 _)) =
      (sectionsAt (pseudoCircleTwistFunctor (an.obj Y) (an.mapIso φ)) V).map
        (piComparison an fun _ : V => Y).op
        ((reprOpen (an.obj Y) (an.mapIso φ) hV).homEquiv (𝟙 _)) :=
    Subtype.ext (funext fun x => by
      change an.map (𝟙 _ ≫ Pi.π _ x) = piComparison an _ ≫ 𝟙 _ ≫ Pi.π _ x
      rw [Category.id_comp, Category.id_comp, piComparison_comp_π])
  rw [h]
  exact (isUniversal_homEquiv_id _).map_of_isIso _

/-- On an open `V` containing both closed points `c` and `d`, `Z(V)` is represented by
an equalizer `ι : E ⟶ Y` of `f = 𝟙` and `φ` (the sections over `V` are the `φ`-invariant maps). -/
def reprBoth {V : Opens (TopCat.of PseudoCircle)} (hc : c ∈ V) (hd : d ∈ V)
    {f : Y ⟶ Y} (hf : f = 𝟙 Y) {E : C} {ι : E ⟶ Y} {w : ι ≫ f = ι ≫ φ.hom}
    (hl : IsLimit (Fork.ofι ι w)) :
    (sectionsAt (pseudoCircleTwistFunctor Y φ) V).RepresentableBy E where
  homEquiv {S} :=
    { toFun k := ⟨fun _ => k ≫ ι, fun p q he => by
        obtain ⟨p, -⟩ := p
        obtain ⟨q, -⟩ := q
        have w' : ι = ι ≫ φ.hom := by rw [← w, hf, Category.comp_id]
        cases p <;> cases q
        all_goals first
          | exact absurd he id
          | exact (Category.comp_id _).symm
          | exact (congrArg (k ≫ ·) w').trans (Category.assoc _ _ _).symm⟩
      invFun s := Fork.IsLimit.lift hl (s.1 ⟨a, mem_of_edge (p := c) True.intro hc⟩) (by
        have hca := s.2 ⟨c, hc⟩ ⟨a, mem_of_edge (p := c) True.intro hc⟩ True.intro
        have hcb := s.2 ⟨c, hc⟩ ⟨b, mem_of_edge (p := c) True.intro hc⟩ True.intro
        have hda := s.2 ⟨d, hd⟩ ⟨a, mem_of_edge (p := c) True.intro hc⟩ True.intro
        have hdb := s.2 ⟨d, hd⟩ ⟨b, mem_of_edge (p := c) True.intro hc⟩ True.intro
        simp only [transition, Iso.refl_hom, Category.comp_id] at hca hcb hda hdb
        rw [hf, Category.comp_id, hda, ← hdb, hcb, ← hca, hda])
      left_inv k := Fork.IsLimit.hom_ext hl (Fork.IsLimit.lift_ι' hl _ _)
      right_inv s := Subtype.ext <| funext fun x => by
        have hca := s.2 ⟨c, hc⟩ ⟨a, mem_of_edge (p := c) True.intro hc⟩ True.intro
        have hcb := s.2 ⟨c, hc⟩ ⟨b, mem_of_edge (p := c) True.intro hc⟩ True.intro
        have hda := s.2 ⟨d, hd⟩ ⟨a, mem_of_edge (p := c) True.intro hc⟩ True.intro
        simp only [transition, Iso.refl_hom, Category.comp_id] at hca hcb hda
        refine (Fork.IsLimit.lift_ι' hl _ _).trans ?_
        obtain ⟨x, hx⟩ := x
        cases x
        · rfl
        · exact hca.trans hcb.symm
        · exact hca
        · exact hda }
  homEquiv_comp _ _ := Subtype.ext <| funext fun _ => Category.assoc _ _ _

/-- On an open `V` containing both closed points, `anSec` of the universal section of
`reprBoth` is universal, since `an` preserves the equalizer of `𝟙` and `φ`. -/
theorem isUniversal_anSec_reprBoth [HasEqualizer (𝟙 Y) φ.hom]
    [PreservesLimit (parallelPair (𝟙 Y) φ.hom) an] {V : Opens (TopCat.of PseudoCircle)}
    (hc : c ∈ V) (hd : d ∈ V) :
    IsUniversal (anSec an Y φ
      ((reprBoth Y φ hc hd rfl (equalizerIsEqualizer (𝟙 Y) φ.hom)).homEquiv (𝟙 _))) := by
  have h : anSec an Y φ
      ((reprBoth Y φ hc hd rfl (equalizerIsEqualizer (𝟙 Y) φ.hom)).homEquiv (𝟙 _)) =
      (reprBoth (an.obj Y) (an.mapIso φ) hc hd (an.map_id Y)
        (isLimitForkMapOfIsLimit an _ (equalizerIsEqualizer (𝟙 Y) φ.hom))).homEquiv (𝟙 _) :=
    Subtype.ext (funext fun _ => by
      change an.map (𝟙 _ ≫ equalizer.ι _ _) = 𝟙 _ ≫ an.map (equalizer.ι _ _)
      rw [Category.id_comp, Category.id_comp])
  rw [h]
  exact isUniversal_homEquiv_id _

/-- For every representation of `Z(V)`, `anSec` of its universal section is universal. -/
theorem isUniversal_anSec [HasFiniteProducts C] [HasFiniteProducts An]
    [PreservesFiniteProducts an] [HasEqualizer (𝟙 Y) φ.hom]
    [PreservesLimit (parallelPair (𝟙 Y) φ.hom) an] {V : Opens (TopCat.of PseudoCircle)}
    {Y' : C} (e : (sectionsAt (pseudoCircleTwistFunctor Y φ) V).RepresentableBy Y') :
    IsUniversal (anSec an Y φ (e.homEquiv (𝟙 Y'))) := by
  by_cases hc : c ∈ V <;> by_cases hd : d ∈ V
  · exact isUniversal_anSec_of an Y φ _ (isUniversal_anSec_reprBoth an Y φ hc hd) e
  · have hV : ∀ x : V, Edge x.1 a → x.1 = c := fun ⟨x, hx⟩ he => by
      cases x <;> first | exact absurd he id | rfl | exact absurd hx hd
    exact isUniversal_anSec_of an Y φ _
      (isUniversal_anSec_reprClosed an Y φ (show Edge c a from True.intro) hc hV) e
  · have hV : ∀ x : V, Edge x.1 a → x.1 = d := fun ⟨x, hx⟩ he => by
      cases x <;> first | exact absurd he id | rfl | exact absurd hx hc
    exact isUniversal_anSec_of an Y φ _
      (isUniversal_anSec_reprClosed an Y φ (show Edge d a from True.intro) hd hV) e
  · have hV : ∀ x : V, ¬ Edge x.1 a := fun ⟨x, hx⟩ he => by
      cases x <;> first | exact absurd he id | exact absurd hx hc | exact absurd hx hd
    exact isUniversal_anSec_of an Y φ _ (isUniversal_anSec_reprOpen an Y φ hV) e

/-- The *analytification of the twisted local system*: along a functor `an` preserving finite
products and the equalizer of `𝟙` and the monodromy `φ`, the twisted local system over the
pseudo-circle with fibre `Y` and monodromy `φ` has as `Z^an` the twisted local system with fibre
`an(Y)` and monodromy `an(φ)`. A representation of `Z(V)` by `Y'` gives one of `Z^an(V)` by
`an(Y')`, through `an` applied to its universal section. -/
def pseudoCircleTwistedAnalytification [HasFiniteProducts C] [HasFiniteProducts An]
    [PreservesFiniteProducts an] [HasEqualizer (𝟙 Y) φ.hom]
    [PreservesLimit (parallelPair (𝟙 Y) φ.hom) an] :
    (pseudoCircleTwisted Y φ).Analytification an where
  toLocalSystemOf := pseudoCircleTwisted (an.obj Y) (an.mapIso φ)
  repr e := reprOfUniversal _ (isUniversal_anSec an Y φ e)
  repr_restrict := by
    intro W V h Y₁ Y₂ eV eW
    have hw : (sectionsAt (pseudoCircleTwistFunctor Y φ) W).map
        (eW.homEquiv.symm ((restrictAt (pseudoCircleTwistFunctor Y φ) h).app (op Y₁)
          (eV.homEquiv (𝟙 Y₁)))).op (eW.homEquiv (𝟙 Y₂)) =
        (restrictAt (pseudoCircleTwistFunctor Y φ) h).app (op Y₁) (eV.homEquiv (𝟙 Y₁)) :=
      (eW.homEquiv_comp _ (𝟙 _)).symm.trans
        ((congrArg eW.homEquiv (Category.comp_id _)).trans (Equiv.apply_symm_apply _ _))
    refine (congrArg ((restrictAt (pseudoCircleTwistFunctor (an.obj Y) (an.mapIso φ)) h).app
      (op (an.obj Y₁))) (reprOfUniversal_homEquiv_id _ _)).trans ?_
    exact (anSec_restrict an Y φ h _).symm.trans
      ((congrArg (anSec an Y φ) hw.symm).trans (anSec_map an Y φ _ _))

end Analytify

noncomputable section AffineModel

open PseudoCircle

open RT.Witnesses.RepresentationTheory.GeometricLanglands.NonabelianHodge.Moduli

/-- The projection `𝔸^{m+n}_ℂ → 𝔸ᵐ_ℂ` onto the first `m` coordinates. -/
def affineFst (m n : ℕ) : (⟨m + n⟩ : AffineSpaceC) ⟶ ⟨m⟩ :=
  (MvPolynomial.rename (Fin.castAdd n) : MvPolynomial (Fin m) ℂ →ₐ[ℂ] _)

/-- The projection `𝔸^{m+n}_ℂ → 𝔸ⁿ_ℂ` onto the last `n` coordinates. -/
def affineSnd (m n : ℕ) : (⟨m + n⟩ : AffineSpaceC) ⟶ ⟨n⟩ :=
  (MvPolynomial.rename (Fin.natAdd m) : MvPolynomial (Fin n) ℂ →ₐ[ℂ] _)

/-- `𝔸^{m+n}_ℂ = 𝔸ᵐ_ℂ × 𝔸ⁿ_ℂ` among affine spaces. -/
def affineFanIsLimit (X Y : AffineSpaceC) :
    IsLimit (BinaryFan.mk (affineFst X.dim Y.dim) (affineSnd X.dim Y.dim)) :=
  BinaryFan.IsLimit.mk _
    (fun {S} f g => (MvPolynomial.aeval (Fin.append
      (fun i => AffineSpaceC.comorph f (MvPolynomial.X i))
      (fun j => AffineSpaceC.comorph g (MvPolynomial.X j))) :
        MvPolynomial (Fin (X.dim + Y.dim)) ℂ →ₐ[ℂ] MvPolynomial (Fin S.dim) ℂ))
    (fun f g => MvPolynomial.algHom_ext fun i =>
      (congrArg (MvPolynomial.aeval _) (MvPolynomial.rename_X _ _)).trans
        ((MvPolynomial.aeval_X _ _).trans (Fin.append_left _ _ _)))
    (fun f g => MvPolynomial.algHom_ext fun j =>
      (congrArg (MvPolynomial.aeval _) (MvPolynomial.rename_X _ _)).trans
        ((MvPolynomial.aeval_X _ _).trans (Fin.append_right _ _ _)))
    (fun {S} f g k hf hg => MvPolynomial.algHom_ext fun i => by
      subst hf hg
      refine Fin.addCases (fun i => ?_) (fun j => ?_) i
      · change _ = MvPolynomial.aeval _ (MvPolynomial.X (Fin.castAdd _ i))
        rw [MvPolynomial.aeval_X, Fin.append_left]
        exact (congrArg _ (MvPolynomial.rename_X _ _)).symm
      · change _ = MvPolynomial.aeval _ (MvPolynomial.X (Fin.natAdd _ j))
        rw [MvPolynomial.aeval_X, Fin.append_right]
        exact (congrArg _ (MvPolynomial.rename_X _ _)).symm)

/-- A binary fan `ℂ^{m+n} → ℂᵐ, ℂⁿ` of coordinate projections is a product. -/
def complexFanIsLimit {m n : ℕ} (p : (⟨m + n⟩ : ComplexSpaceC) ⟶ ⟨m⟩)
    (q : (⟨m + n⟩ : ComplexSpaceC) ⟶ ⟨n⟩) (hp : ∀ z i, p.1 z i = z (Fin.castAdd n i))
    (hq : ∀ z j, q.1 z j = z (Fin.natAdd m j)) : IsLimit (BinaryFan.mk p q) :=
  BinaryFan.IsLimit.mk _
    (fun f g => ⟨fun z => Fin.append (f.1 z) (g.1 z), AnalyticOnNhd.pi fun k => by
      refine Fin.addCases (fun i => ?_) (fun j => ?_) k
      · simp only [Fin.append_left]
        exact analyticOnNhd_pi_iff.1 f.2 i
      · simp only [Fin.append_right]
        exact analyticOnNhd_pi_iff.1 g.2 j⟩)
    (fun f g => Subtype.ext (funext fun z => funext fun i => by
      exact (hp _ _).trans (Fin.append_left _ _ _)))
    (fun f g => Subtype.ext (funext fun z => funext fun j => by
      exact (hq _ _).trans (Fin.append_right _ _ _)))
    (fun f g k hf hg => Subtype.ext (funext fun z => funext fun i => by
      subst hf hg
      refine Fin.addCases (fun i => ?_) (fun j => ?_) i
      · exact ((hp _ _).symm.trans (Fin.append_left _ _ _).symm :)
      · exact ((hq _ _).symm.trans (Fin.append_right _ _ _).symm :)))

/-- The projection `ℂ^{m+n} → ℂᵐ`. -/
def complexFst (m n : ℕ) : (⟨m + n⟩ : ComplexSpaceC) ⟶ ⟨m⟩ :=
  ⟨fun z i => z (Fin.castAdd n i), AnalyticOnNhd.pi fun i =>
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin (m + n) => ℂ)
      (Fin.castAdd n i)).analyticOnNhd _⟩

/-- The projection `ℂ^{m+n} → ℂⁿ`. -/
def complexSnd (m n : ℕ) : (⟨m + n⟩ : ComplexSpaceC) ⟶ ⟨n⟩ :=
  ⟨fun z j => z (Fin.natAdd m j), AnalyticOnNhd.pi fun j =>
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin (m + n) => ℂ)
      (Fin.natAdd m j)).analyticOnNhd _⟩

instance : HasBinaryProducts AffineSpaceC :=
  @hasBinaryProducts_of_hasLimit_pair _ _ fun {X Y} =>
    HasLimit.mk ⟨_, affineFanIsLimit X Y⟩

instance : HasTerminal AffineSpaceC := affineSpaceCIsTerminal.hasTerminal

instance : HasFiniteProducts AffineSpaceC := hasFiniteProducts_of_has_binary_and_terminal

instance : HasBinaryProducts ComplexSpaceC :=
  @hasBinaryProducts_of_hasLimit_pair _ _ fun {X Y} =>
    HasLimit.mk ⟨_, complexFanIsLimit (complexFst X.dim Y.dim) (complexSnd X.dim Y.dim)
      (fun _ _ => rfl) (fun _ _ => rfl)⟩

instance : HasTerminal ComplexSpaceC := complexSpaceCIsTerminal.hasTerminal

instance : HasFiniteProducts ComplexSpaceC := hasFiniteProducts_of_has_binary_and_terminal

instance (X Y : AffineSpaceC) : PreservesLimit (pair X Y) analytifyAffine :=
  preservesLimit_of_preserves_limit_cone (affineFanIsLimit X Y)
    ((isLimitMapConeBinaryFanEquiv analytifyAffine _ _).symm
      (complexFanIsLimit _ _
        (fun z i => MvPolynomial.eval_X (R := ℂ) (f := z) (n := Fin.castAdd Y.dim i) ▸
          congrArg (MvPolynomial.eval z) (MvPolynomial.rename_X _ _))
        (fun z j => MvPolynomial.eval_X (R := ℂ) (f := z) (n := Fin.natAdd X.dim j) ▸
          congrArg (MvPolynomial.eval z) (MvPolynomial.rename_X _ _))))

instance : PreservesLimitsOfShape (Discrete WalkingPair) analytifyAffine where
  preservesLimit {K} := preservesLimit_of_iso_diagram analytifyAffine (diagramIsoPair K).symm

instance : PreservesLimit (Functor.empty.{0} AffineSpaceC) analytifyAffine :=
  preservesLimit_of_preserves_limit_cone
    (IsTerminal.ofIso affineSpaceCIsTerminal (Iso.refl _) : IsLimit (asEmptyCone _))
    ((isLimitMapConeEmptyConeEquiv analytifyAffine _).symm
      (analytifyAffine_isTerminal affineSpaceCIsTerminal))

instance : PreservesLimitsOfShape (Discrete.{0} PEmpty) analytifyAffine :=
  preservesLimitsOfShape_pempty_of_preservesTerminal _

instance : PreservesFiniteProducts analytifyAffine :=
  PreservesFiniteProducts.of_preserves_binary_and_terminal _

/-- The `ℂ`-algebra map `X ↦ -X` of `ℂ[X]`. -/
def negXAlgHom : MvPolynomial (Fin 1) ℂ →ₐ[ℂ] MvPolynomial (Fin 1) ℂ :=
  MvPolynomial.aeval fun _ => -MvPolynomial.X 0

theorem negXAlgHom_X (i : Fin 1) : negXAlgHom (MvPolynomial.X i) = -MvPolynomial.X i := by
  rw [negXAlgHom, MvPolynomial.aeval_X, Subsingleton.elim i 0]

theorem negXAlgHom_comp : negXAlgHom.comp negXAlgHom = AlgHom.id ℂ _ :=
  MvPolynomial.algHom_ext fun i => by
    rw [AlgHom.comp_apply, negXAlgHom_X, map_neg, negXAlgHom_X, neg_neg, AlgHom.id_apply]

theorem eval_negXAlgHom_X (w : Fin 1 → ℂ) (j : Fin 1) :
    MvPolynomial.eval w (negXAlgHom (MvPolynomial.X j)) = -(w j) := by
  rw [negXAlgHom_X, map_neg, MvPolynomial.eval_X]

/-- The automorphism `x ↦ -x` of `𝔸¹_ℂ` among affine spaces (`X ↦ -X` on `ℂ[X]`). -/
def negA1Affine : (⟨1⟩ : AffineSpaceC) ≅ ⟨1⟩ where
  hom := negXAlgHom
  inv := negXAlgHom
  hom_inv_id := negXAlgHom_comp
  inv_hom_id := negXAlgHom_comp

/-- The origin `𝔸⁰_ℂ → 𝔸¹_ℂ`, the fixed locus of `x ↦ -x`. -/
def originA1Affine : (⟨0⟩ : AffineSpaceC) ⟶ ⟨1⟩ :=
  (MvPolynomial.aeval fun _ : Fin 1 => (0 : MvPolynomial (Fin 0) ℂ) :
    MvPolynomial (Fin 1) ℂ →ₐ[ℂ] MvPolynomial (Fin 0) ℂ)

theorem originA1Affine_comp :
    originA1Affine ≫ 𝟙 _ = originA1Affine ≫ negA1Affine.hom := by
  refine MvPolynomial.algHom_ext fun i => ?_
  change MvPolynomial.aeval (fun _ : Fin 1 => (0 : MvPolynomial (Fin 0) ℂ)) (MvPolynomial.X i) =
    MvPolynomial.aeval (fun _ : Fin 1 => (0 : MvPolynomial (Fin 0) ℂ))
      (negXAlgHom (MvPolynomial.X i))
  rw [negXAlgHom_X, map_neg, MvPolynomial.aeval_X, neg_zero]

/-- A polynomial map `S → 𝔸¹_ℂ` invariant under `x ↦ -x` is `0`. -/
theorem comorph_X_eq_zero {S : AffineSpaceC} (g : S ⟶ ⟨1⟩)
    (hg : g ≫ 𝟙 _ = g ≫ negA1Affine.hom) (i : Fin 1) :
    AffineSpaceC.comorph g (MvPolynomial.X i) = 0 := by
  have h := congrArg (fun k => AffineSpaceC.comorph k (MvPolynomial.X i)) hg
  change AffineSpaceC.comorph g (MvPolynomial.X i) =
    AffineSpaceC.comorph g (negXAlgHom (MvPolynomial.X i)) at h
  rw [negXAlgHom_X, map_neg] at h
  have h2 : (2 : ℂ) • AffineSpaceC.comorph g (MvPolynomial.X i) = 0 := by
    rw [two_smul]; exact eq_neg_iff_add_eq_zero.1 h
  exact (smul_eq_zero.1 h2).resolve_left two_ne_zero

/-- The origin is the equalizer of `𝟙` and `x ↦ -x` among affine spaces. -/
def originA1AffineIsLimit : IsLimit (Fork.ofι originA1Affine originA1Affine_comp) :=
  Fork.IsLimit.mk _ (fun s => affineSpaceCIsTerminal.from s.pt)
    (fun s => MvPolynomial.algHom_ext fun i => by
      change AffineSpaceC.comorph (affineSpaceCIsTerminal.from s.pt)
        (MvPolynomial.aeval (fun _ : Fin 1 => (0 : MvPolynomial (Fin 0) ℂ)) (MvPolynomial.X i)) =
          AffineSpaceC.comorph s.ι (MvPolynomial.X i)
      rw [comorph_X_eq_zero s.ι s.condition, MvPolynomial.aeval_X, map_zero])
    (fun _ _ _ => affineSpaceCIsTerminal.hom_ext _ _)

instance : HasEqualizer (𝟙 (⟨1⟩ : AffineSpaceC)) negA1Affine.hom :=
  HasLimit.mk ⟨_, originA1AffineIsLimit⟩

/-- The analytification of the origin, `0 : ℂ⁰ → ℂ`, is the equalizer of `𝟙` and
`z ↦ -z` among the spaces `ℂⁿ`. -/
def originA1AnIsLimit :
    IsLimit (Fork.ofι (analytifyAffine.map originA1Affine)
      (by simp only [← Functor.map_comp, originA1Affine_comp]) :
      Fork (analytifyAffine.map (𝟙 _)) (analytifyAffine.map negA1Affine.hom)) :=
  Fork.IsLimit.mk _ (fun s => complexSpaceCIsTerminal.from s.pt)
    (fun s => Subtype.ext (funext fun z => funext fun (j : Fin 1) => by
      have hc := congrArg (fun k => k.1 z j) s.condition
      have e1 := eval_negXAlgHom_X (s.ι.1 z) j
      have key : s.ι.1 z j = -(s.ι.1 z j) :=
        (MvPolynomial.eval_X (f := (s.ι.1 z : Fin 1 → ℂ)) (n := j)).symm.trans (hc.trans e1)
      change MvPolynomial.eval (complexSpaceCIsTerminal.from s.pt |>.1 z : Fin 0 → ℂ)
        (MvPolynomial.aeval (fun _ : Fin 1 => (0 : MvPolynomial (Fin 0) ℂ)) (MvPolynomial.X j)) =
          s.ι.1 z j
      rw [MvPolynomial.aeval_X, map_zero]
      exact (self_eq_neg.1 key).symm))
    (fun _ _ _ => complexSpaceCIsTerminal.hom_ext _ _)

instance : PreservesLimit (parallelPair (𝟙 (⟨1⟩ : AffineSpaceC)) negA1Affine.hom)
    analytifyAffine :=
  preservesLimit_of_preserves_limit_cone originA1AffineIsLimit
    ((isLimitMapConeForkEquiv analytifyAffine originA1Affine_comp).symm originA1AnIsLimit)

/-- The *twisted local system of affine spaces* over the pseudo-circle with fibre `𝔸¹_ℂ` and
monodromy `x ↦ -x`, in the category of the affine spaces `𝔸ⁿ_ℂ` (a full subcategory of
`ℂ`-schemes): constant on `{a, b, c}` and on `{a, b, d}`, with transition `x ↦ -x` from
`{a, b, d}` to `{b}`. -/
def twistedA1AffinePseudoCircle : LocalSystemOf AffineSpaceC (TopCat.of PseudoCircle) :=
  pseudoCircleTwisted ⟨1⟩ negA1Affine

/-- The *analytification* `Z^an` of the twisted local system `Z` with fibre `𝔸¹_ℂ` and monodromy
`x ↦ -x` over the pseudo-circle, along the analytification `𝔸ⁿ_ℂ ↦ ℂⁿ` into complex spaces with
holomorphic maps: `Z^an` is the twisted local system with fibre `(𝔸¹_ℂ)^an = ℂ` and monodromy
`z ↦ -z`; `Z^an(V)` is represented by `an(Y)` whenever `Z(V)` is represented by `Y`, and its
restrictions are `an` of those of `Z` (not all identities: the transition from `{a, b, d}` to
`{b}` is `z ↦ -z`). Simpson's associated local system `Z^an` (simpson-moduli-ii §6, p. 13)
with nontrivial monodromy. -/
def twistedA1PseudoCircleAn : twistedA1AffinePseudoCircle.Analytification analytifyAffine :=
  pseudoCircleTwistedAnalytification analytifyAffine ⟨1⟩ negA1Affine

/-- Non-instance (nontrivial monodromy of `Z^an`): the identity of `ℂ = (𝔸¹_ℂ)^an`, the
universal section of `Z^an` over `{a}`, is not the value at `a` of a global section of `Z^an`,
since going round the circle multiplies it by `-1`. -/
theorem not_exists_twistedA1PseudoCircleAn_global_section :
    ¬ ∃ s : (sectionsAt twistedA1PseudoCircleAn.toLocalSystemOf.functor ⊤).obj
        (op (analytifyAffine.obj ⟨1⟩)),
      s.1 ⟨a, True.intro⟩ = 𝟙 (analytifyAffine.obj ⟨1⟩) := fun h => by
  have h1 := (exists_twisted_global_section_iff (analytifyAffine.obj ⟨1⟩)
    (analytifyAffine.mapIso negA1Affine) _).1 h
  have h2 := congrArg (fun k : analytifyAffine.obj ⟨1⟩ ⟶ analytifyAffine.obj ⟨1⟩ =>
    k.1 (fun _ => (1 : ℂ)) (0 : Fin 1)) h1
  have h3 : -(1 : ℂ) = 1 := (eval_negXAlgHom_X (fun _ => (1 : ℂ)) 0).symm.trans h2
  norm_num at h3

end AffineModel

end TopCat.LocalSystemOf

namespace CovariantDerivative

open scoped Manifold

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {E : Type} [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] {H : Type} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] {F : Type} [NormedAddCommGroup F]
  [NormedSpace 𝕜 F] {V : M → Type} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module 𝕜 (V x)] [∀ x : M, TopologicalSpace (V x)]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul 𝕜 (V x)] [FiberBundle F V]
  [VectorBundle 𝕜 F V]

/-- Degenerate case: the zero section over any open is a section of `flatSectionsSheaf ∇`. -/
theorem zero_mem_flatSections (cov : CovariantDerivative I F V) (U : Opens (TopCat.of M)) :
    ∃ s : cov.flatSectionsSheaf.1.obj (op U), ∀ x, s.1 x = 0 :=
  ⟨⟨fun x : U => (0 : V x), fun x =>
    ⟨U, x.2, 𝟙 U, 0, fun _ => rfl, fun y _ =>
      ⟨(Bundle.contMDiff_zeroSection _ _).mdifferentiableAt one_ne_zero,
        congrFun cov.zero y⟩⟩⟩,
    fun _ => rfl⟩

/-- Characterisation: the sum of two sections of `flatSectionsSheaf ∇` over `U` is one. -/
theorem add_mem_flatSections (cov : CovariantDerivative I F V) {U : Opens (TopCat.of M)}
    (s t : cov.flatSectionsSheaf.1.obj (op U)) :
    ∃ u : cov.flatSectionsSheaf.1.obj (op U), ∀ x, u.1 x = s.1 x + t.1 x := by
  refine ⟨⟨fun x => s.1 x + t.1 x, fun x => ?_⟩, fun _ => rfl⟩
  obtain ⟨V₁, hx₁, i₁, σ, hσ, h₁⟩ := s.2 x
  obtain ⟨V₂, hx₂, i₂, τ, hτ, h₂⟩ := t.2 x
  refine ⟨V₁ ⊓ V₂, ⟨hx₁, hx₂⟩, homOfLE (inf_le_left.trans i₁.le), σ + τ,
    fun y => ?_, fun y hy => ?_⟩
  · exact congrArg₂ (· + ·) (hσ ⟨y.1, (inf_le_left : V₁ ⊓ V₂ ≤ V₁) y.2⟩)
      (hτ ⟨y.1, (inf_le_right : V₁ ⊓ V₂ ≤ V₂) y.2⟩)
  · obtain ⟨d₁, c₁⟩ := h₁ y ((inf_le_left : V₁ ⊓ V₂ ≤ V₁) hy)
    obtain ⟨d₂, c₂⟩ := h₂ y ((inf_le_right : V₁ ⊓ V₂ ≤ V₂) hy)
    refine ⟨mdifferentiableAt_add_section d₁ d₂, ?_⟩
    rw [cov.isCovariantDerivativeOnUniv.add d₁ d₂, c₁, c₂, add_zero]

/-- Over `K = 𝕜` the compatibility `hK` holds: a constant `𝕜`-multiple of a section flat
on `U` is flat on `U` (the Leibniz rule with constant scalars). -/
theorem flatPrelocal_pred_smul (cov : CovariantDerivative I F V) (c : 𝕜)
    {U : Opens (TopCat.of M)} (v : Π x : U, V x) (hv : (flatPrelocal cov).pred v) :
    (flatPrelocal cov).pred (c • v) := by
  obtain ⟨σ, hσ, h₁⟩ := hv
  refine ⟨c • σ, fun y => congrArg (c • ·) (hσ y), fun y hy => ?_⟩
  obtain ⟨d₁, c₁⟩ := h₁ y hy
  refine ⟨d₁.smul_const_section, ?_⟩
  rw [cov.isCovariantDerivativeOnUniv.smul_const c d₁, c₁, smul_zero]

/-- Under the compatibility `hK` the span adds nothing: a `K`-linear combination of
sections flat on `U` is flat on `U` (additivity, and `hK` for the scalars). -/
theorem span_flatPrelocal_iff (K : Type) [Field K] [∀ x, Module K (V x)]
    (cov : CovariantDerivative I F V)
    (hK : ∀ (c : K) {U : Opens (TopCat.of M)} (v : Π x : U, V x),
      (flatPrelocal cov).pred v → (flatPrelocal cov).pred (c • v))
    {U : Opens (TopCat.of M)} (v : Π x : U, V x) :
    v ∈ Submodule.span K {w : Π x : U, V x | (flatPrelocal cov).pred w} ↔
      (flatPrelocal cov).pred v := by
  refine ⟨fun h => ?_, fun h => Submodule.subset_span h⟩
  induction h using Submodule.span_induction with
  | mem w hw => exact hw
  | zero =>
    exact ⟨0, fun _ => rfl, fun y _ =>
      ⟨(Bundle.contMDiff_zeroSection _ _).mdifferentiableAt one_ne_zero, congrFun cov.zero y⟩⟩
  | add a b _ _ ha hb =>
    obtain ⟨σ, hσ, h₁⟩ := ha
    obtain ⟨τ, hτ, h₂⟩ := hb
    refine ⟨σ + τ, fun y => congrArg₂ (· + ·) (hσ y) (hτ y), fun y hy => ?_⟩
    obtain ⟨d₁, c₁⟩ := h₁ y hy
    obtain ⟨d₂, c₂⟩ := h₂ y hy
    refine ⟨mdifferentiableAt_add_section d₁ d₂, ?_⟩
    rw [cov.isCovariantDerivativeOnUniv.add d₁ d₂, c₁, c₂, add_zero]
  | smul c a _ ha => exact hK c a ha

/-- Under the compatibility `hK` a section satisfies `flatSpanPrelocal` (it is a `K`-linear
combination of sections flat on `U`) iff it is flat on `U`. -/
theorem flatSpanPrelocal_pred_iff (K : Type) [Field K] [∀ x, Module K (V x)]
    (cov : CovariantDerivative I F V)
    (hK : ∀ (c : K) {U : Opens (TopCat.of M)} (v : Π x : U, V x),
      (flatPrelocal cov).pred v → (flatPrelocal cov).pred (c • v))
    {U : Opens (TopCat.of M)} (v : Π x : U, V x) :
    (flatSpanPrelocal K cov hK).pred v ↔ (flatPrelocal cov).pred v :=
  span_flatPrelocal_iff K cov hK v

/-- Agreement (characterisation 2): under the compatibility `hK` (for instance `K = 𝕜`,
`flatPrelocal_pred_smul`) the sections of `flatSectionsModuleSheaf K ∇ hK` over `U` (the
submodule `flatSubmodule K ∇ hK U`) are exactly those of `flatSectionsSheaf ∇`. -/
theorem mem_flatSubmodule_iff (K : Type) [Field K] [∀ x, Module K (V x)]
    (cov : CovariantDerivative I F V)
    (hK : ∀ (c : K) {U : Opens (TopCat.of M)} (v : Π x : U, V x),
      (flatPrelocal cov).pred v → (flatPrelocal cov).pred (c • v))
    (U : Opens (TopCat.of M)) (v : Π x : U, V x) :
    v ∈ cov.flatSubmodule K hK U ↔ ∃ s : cov.flatSectionsSheaf.1.obj (op U), s.1 = v := by
  refine ⟨fun h => ⟨⟨v, fun x => ?_⟩, rfl⟩, ?_⟩
  · obtain ⟨W, hxW, i, hW⟩ := h x
    exact ⟨W, hxW, i, (span_flatPrelocal_iff K cov hK _).1 hW⟩
  · rintro ⟨s, rfl⟩ x
    obtain ⟨W, hxW, i, hW⟩ := s.2 x
    exact ⟨W, hxW, i, (span_flatPrelocal_iff K cov hK _).2 hW⟩

omit [VectorBundle 𝕜 F V] in
/-- Non-instance: a global section `σ` differentiable at `x ∈ U` with `∇σ(x) ≠ 0` does not
restrict to a section of `flatSectionsSheaf ∇` over `U`. -/
theorem not_mem_flatSections_of_ne_zero (cov : CovariantDerivative I F V)
    {U : Opens (TopCat.of M)} (σ : Π x, V x) {x : M} (hx : x ∈ U)
    (hσ : MDifferentiableAt I (I.prod 𝓘(𝕜, F)) (fun y => TotalSpace.mk' F y (σ y)) x)
    (hne : cov σ x ≠ 0) :
    ¬ ∃ s : cov.flatSectionsSheaf.1.obj (op U), ∀ y, s.1 y = σ y := by
  rintro ⟨s, hs⟩
  obtain ⟨W, hxW, i, τ, hτ, h⟩ := s.2 ⟨x, hx⟩
  obtain ⟨hτd, hτ0⟩ := h x hxW
  refine hne ((cov.isCovariantDerivativeOnUniv.congr_of_eventuallyEq hσ hτd Filter.univ_mem
    ?_).trans hτ0)
  exact Filter.eventually_of_mem (W.isOpen.mem_nhds hxW) fun y hy =>
    ((hτ ⟨y, hy⟩).trans (hs _)).symm

/-- Non-instance: under the compatibility `hK`, a global section `σ` differentiable at `x ∈ U`
with `∇σ(x) ≠ 0` does not restrict into `flatSubmodule K ∇ hK U`. -/
theorem not_mem_flatSubmodule_of_ne_zero (K : Type) [Field K] [∀ x, Module K (V x)]
    (cov : CovariantDerivative I F V)
    (hK : ∀ (c : K) {U : Opens (TopCat.of M)} (v : Π x : U, V x),
      (flatPrelocal cov).pred v → (flatPrelocal cov).pred (c • v))
    {U : Opens (TopCat.of M)} (σ : Π x, V x) {x : M} (hx : x ∈ U)
    (hσ : MDifferentiableAt I (I.prod 𝓘(𝕜, F)) (fun y => TotalSpace.mk' F y (σ y)) x)
    (hne : cov σ x ≠ 0) :
    (fun y : U => σ y) ∉ cov.flatSubmodule K hK U := by
  rw [mem_flatSubmodule_iff K cov hK]
  rintro ⟨s, hs⟩
  exact not_mem_flatSections_of_ne_zero cov σ hx hσ hne ⟨s, fun y => congrFun hs y⟩

end CovariantDerivative

namespace CovariantDerivative

open scoped Manifold
open ConnectionSanity

section Trivial

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {F : Type} [NormedAddCommGroup F]
  [NormedSpace ℝ F]

/-- A constant section of `E × F` is flat for `d` on every open. -/
theorem flatPrelocal_trivialCov_const (c : F) (U : Opens (TopCat.of E)) :
    (flatPrelocal (trivialCov (E := E) (F := F))).pred (fun _ : U => c) :=
  ⟨fun _ => c, fun _ => rfl, fun _ _ =>
    ⟨(mdifferentiableAt_section _ _).2 (mdifferentiableAt_iff_differentiableAt.2
      (differentiableAt_const c)), fderiv_const_apply c⟩⟩

/-- Test, positive half (generic scalars): for `d` on `E × F`, a constant section lies in
`flatSubmodule K d hK U` for any field `K` acting on `F` and compatible with `d`. -/
theorem const_mem_flatSubmodule_trivialCov (K : Type) [Field K] [Module K F]
    (hK : ∀ (c : K) {U : Opens (TopCat.of E)} (v : Π x : U, Trivial E F x),
      (flatPrelocal (trivialCov (E := E) (F := F))).pred v →
        (flatPrelocal (trivialCov (E := E) (F := F))).pred (c • v))
    (c : F) (U : Opens (TopCat.of E)) :
    (fun _ : U => c) ∈ (trivialCov (E := E) (F := F)).flatSubmodule K hK U := fun x =>
  ⟨U, x.2, 𝟙 U, Submodule.subset_span (flatPrelocal_trivialCov_const c U)⟩

end Trivial

/-- For the connection `d` on the trivial line bundle `ℝ × ℝ`, the constant section `1`
lies in `flatSubmodule ℝ d U`, and the identity section `x ↦ x` does not (on a nonempty `U`). -/
theorem trivialCov_flatSubmodule_test (U : Opens (TopCat.of ℝ)) {x : ℝ} (hx : x ∈ U) :
    (fun _ : U => (1 : ℝ)) ∈ (trivialCov (E := ℝ) (F := ℝ)).flatSubmodule ℝ
        (flatPrelocal_pred_smul trivialCov) U ∧
      (fun y : U => (y.1 : ℝ)) ∉ (trivialCov (E := ℝ) (F := ℝ)).flatSubmodule ℝ
        (flatPrelocal_pred_smul trivialCov) U := by
  refine ⟨const_mem_flatSubmodule_trivialCov ℝ _ 1 U, fun hmem => ?_⟩
  refine not_mem_flatSections_of_ne_zero trivialCov (fun y : ℝ => y) hx
    ((mdifferentiableAt_section _ _).2 (mdifferentiableAt_iff_differentiableAt.2
      differentiableAt_id)) (fun h => ?_) ⟨⟨fun y : U => (y.1 : ℝ), fun y => ?_⟩, fun _ => rfl⟩
  · have h1 := congrArg (fun f : ℝ →L[ℝ] ℝ => f 1) h
    simp only [trivialCov, fderiv_fun_id, ContinuousLinearMap.id_apply] at h1
    exact one_ne_zero h1
  · obtain ⟨W, hyW, i, hW⟩ := hmem y
    exact ⟨W, hyW, i,
      (span_flatPrelocal_iff ℝ trivialCov (flatPrelocal_pred_smul trivialCov) _).1 hW⟩

/-- Helper (`K = ℂ`, the source's case): the complex connection `d` on `ℂ × ℂ` over the plane is
compatible with `ℂ`: a constant `ℂ`-multiple of a section flat on `U` is flat on `U`
(`d(c σ) = c dσ`). -/
theorem flatPrelocal_pred_smul_trivialComplexCovPlane (c : ℂ) {U : Opens (TopCat.of ℂ)}
    (v : Π x : U, Trivial ℂ ℂ x)
    (hv : (flatPrelocal trivialComplexCovPlane.toCovariantDerivative).pred v) :
    (flatPrelocal trivialComplexCovPlane.toCovariantDerivative).pred (c • v) := by
  obtain ⟨σ, hσ, h₁⟩ := hv
  refine ⟨c • σ, fun y => congrArg (c • ·) (hσ y), fun y hy => ?_⟩
  obtain ⟨d₁, c₁⟩ := h₁ y hy
  have hd : DifferentiableAt ℝ (σ : ℂ → ℂ) y :=
    mdifferentiableAt_iff_differentiableAt.1 ((mdifferentiableAt_section _ _).1 d₁)
  refine ⟨(mdifferentiableAt_section _ _).2 (mdifferentiableAt_iff_differentiableAt.2
    (hd.const_smul c)), ?_⟩
  have c₂ : fderiv ℝ (σ : ℂ → ℂ) y = 0 := c₁
  change fderiv ℝ (c • (σ : ℂ → ℂ)) y = 0
  rw [fderiv_const_smul hd c, c₂, smul_zero]

/-- Complex scalars: for the complex connection `d` on the trivial line bundle `ℂ × ℂ` over the
plane, `flatSubmodule ℂ` is a `ℂ`-submodule containing the constant section `1`, hence
`i • 1`. -/
theorem I_smul_const_mem_flatSubmodule_trivialComplexCovPlane (U : Opens (TopCat.of ℂ)) :
    (Complex.I • fun _ : U => (1 : ℂ)) ∈
      trivialComplexCovPlane.toCovariantDerivative.flatSubmodule ℂ
        flatPrelocal_pred_smul_trivialComplexCovPlane U :=
  Submodule.smul_mem _ _ (const_mem_flatSubmodule_trivialCov ℂ _ 1 U)

/-- Non-instance (`K = ℂ`, the source's case): for the complex connection `d` on `ℂ × ℂ` over the
plane, the identity section `z ↦ z` (not parallel: `dz ≠ 0`) is not in `flatSubmodule ℂ d U`
on a nonempty `U`, although `ℂ`-linear combinations of flat sections are allowed. -/
theorem id_not_mem_flatSubmodule_trivialComplexCovPlane (U : Opens (TopCat.of ℂ)) {x : ℂ}
    (hx : x ∈ U) :
    (fun y : U => (y.1 : ℂ)) ∉ trivialComplexCovPlane.toCovariantDerivative.flatSubmodule ℂ
      flatPrelocal_pred_smul_trivialComplexCovPlane U := by
  refine not_mem_flatSubmodule_of_ne_zero ℂ trivialComplexCovPlane.toCovariantDerivative
    flatPrelocal_pred_smul_trivialComplexCovPlane (fun y : ℂ => y) hx
    ((mdifferentiableAt_section _ _).2 (mdifferentiableAt_iff_differentiableAt.2
      differentiableAt_id)) fun h => ?_
  have h1 := congrArg (fun f : ℂ →L[ℝ] ℂ => f 1) h
  change (fderiv ℝ (fun y : ℂ => y) x) 1 = (0 : ℂ) at h1
  simp only [fderiv_fun_id, ContinuousLinearMap.id_apply] at h1
  exact one_ne_zero h1

end CovariantDerivative
