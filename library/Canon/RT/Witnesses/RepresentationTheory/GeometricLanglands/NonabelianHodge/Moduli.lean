import Canon.RepresentationTheory.GeometricLanglands.NonabelianHodge.Moduli
import Mathlib.Analysis.Analytic.Composition
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Topology.Connected.TotallyDisconnected
import Mathlib.Topology.Irreducible

open CategoryTheory Limits Opposite TopologicalSpace Topology

noncomputable section

namespace RT.Witnesses.RepresentationTheory.GeometricLanglands.NonabelianHodge.Moduli

open TopCat TopCat.LocalSystemOf

universe u

variable {C : Type u} [Category.{0} C] {T : TopCat.{0}}

/-- `S ↦ (V ↦ continuous maps V → discrete Hom(S, Y))`, as presheaves on `T`. -/
def constPresheaf (T : TopCat.{0}) (Y : C) : Cᵒᵖ ⥤ (Opens T)ᵒᵖ ⥤ Type :=
  yoneda.obj Y ⋙ TopCat.discrete ⋙ yoneda ⋙
    (Functor.whiskeringLeft _ _ _).obj (Opens.toTopCat T).op

/-- The constant local system's functor, `S ↦ sheafToTop (discrete Hom(S, Y))`. -/
def constFunctor (T : TopCat.{0}) (Y : C) : Cᵒᵖ ⥤ T.Sheaf (Type) :=
  ObjectProperty.lift _ (constPresheaf T Y) fun S =>
    (sheafToTop (X := T) (TopCat.discrete.obj (S.unop ⟶ Y))).2

/-- The constant map with value `a`. -/
def constHom (V : Opens T) {A : Type} (a : A) :
    (Opens.toTopCat T).obj V ⟶ TopCat.discrete.obj A :=
  TopCat.ofHom (X := (Opens.toTopCat T).obj V) (Y := TopCat.discrete.obj A)
    ⟨fun _ => a, continuous_const⟩

/-- A map from a preconnected open to a discrete space is constant. -/
theorem apply_eq_of_isPreconnected {V : Opens T} (hV : IsPreconnected (V : Set T)) {A : Type}
    (f : (Opens.toTopCat T).obj V ⟶ TopCat.discrete.obj A) (x y : (Opens.toTopCat T).obj V) :
    f x = f y :=
  haveI : PreconnectedSpace ((Opens.toTopCat T).obj V) := Subtype.preconnectedSpace hV
  PreconnectedSpace.constant inferInstance f.hom.continuous

/-- A section of the constant system over `V` as a continuous map. -/
abbrev Sec (T : TopCat.{0}) (Y : C) (V : Opens T) (S : C) : Type :=
  (Opens.toTopCat T).obj V ⟶ TopCat.discrete.obj (S ⟶ Y)

/-- Read a section of `Z(V)(S)` as a continuous map `V → discrete Hom(S, Y)`. -/
def toSec {Y : C} {V : Opens T} {S : C} (f : (sectionsAt (constFunctor T Y) V).obj (op S)) :
    Sec T Y V S := f

/-- A continuous map `V → discrete Hom(S, Y)` as a section of `Z(V)(S)`. -/
def ofSec {Y : C} {V : Opens T} {S : C} (f : Sec T Y V S) :
    (sectionsAt (constFunctor T Y) V).obj (op S) := f

/-- Sections of the constant system agree if they agree pointwise. -/
theorem sec_ext {Y : C} {V : Opens T} {S : C}
    {f g : (sectionsAt (constFunctor T Y) V).obj (op S)} (h : ∀ x, toSec f x = toSec g x) :
    f = g :=
  ConcreteCategory.hom_ext (toSec f) (toSec g) h

/-- Restriction of the constant system is restriction of maps. -/
theorem toSec_restrict {Y : C} {W V : Opens T} (h : W ≤ V) {S : C}
    (f : (sectionsAt (constFunctor T Y) V).obj (op S)) (x : (Opens.toTopCat T).obj W) :
    toSec ((restrictAt (constFunctor T Y) h).app (op S) f) x = toSec f ⟨x.1, h x.2⟩ :=
  rfl

/-- On a connected open, `Z(V)` is represented by the fibre `Y`. -/
def reprConnected (Y : C) {V : Opens T} (hV : IsConnected (V : Set T)) :
    (sectionsAt (constFunctor T Y) V).RepresentableBy Y where
  homEquiv :=
    { toFun g := ofSec (constHom V g)
      invFun f := toSec f ⟨hV.nonempty.some, hV.nonempty.some_mem⟩
      left_inv _ := rfl
      right_inv f := sec_ext fun x =>
        apply_eq_of_isPreconnected hV.isPreconnected (toSec f) _ x }
  homEquiv_comp _ _ := rfl

/-- A map out of an empty open. -/
def emptyHom {V : Opens T} (hV : (V : Set T) = ∅) (A : Type) :
    (Opens.toTopCat T).obj V ⟶ TopCat.discrete.obj A :=
  haveI : IsEmpty ((Opens.toTopCat T).obj V) :=
    ⟨fun x => absurd x.2 (by rw [← SetLike.mem_coe, hV]; exact id)⟩
  TopCat.ofHom (X := (Opens.toTopCat T).obj V) (Y := TopCat.discrete.obj A)
    ⟨isEmptyElim, ⟨fun s _ => by
      rw [Set.eq_empty_of_isEmpty (isEmptyElim ⁻¹' s)]; exact isOpen_empty⟩⟩

/-- On the empty open, `Z(∅)` is represented by a terminal object. -/
def reprEmpty (Y : C) {P : C} (hP : IsTerminal P) {V : Opens T} (hV : (V : Set T) = ∅) :
    (sectionsAt (constFunctor T Y) V).RepresentableBy P where
  homEquiv {S} :=
    { toFun _ := ofSec (emptyHom hV _)
      invFun _ := hP.from S
      left_inv _ := hP.hom_ext _ _
      right_inv _ := sec_ext fun x => absurd x.2 (by rw [← SetLike.mem_coe, hV]; exact id) }
  homEquiv_comp _ _ := sec_ext fun x => absurd x.2 (by rw [← SetLike.mem_coe, hV]; exact id)

/-- Between connected opens `W ⊆ V` the restriction of the constant system is an iso. -/
theorem isIso_restrict (Y : C) {W V : Opens T} (h : W ≤ V) (hW : IsConnected (W : Set T))
    (hV : IsConnected (V : Set T)) : IsIso (restrictAt (constFunctor T Y) h) := by
  have happ : ∀ S : Cᵒᵖ, IsIso ((restrictAt (constFunctor T Y) h).app S) := by
    rintro ⟨S⟩
    rw [isIso_iff_bijective]
    let w : (Opens.toTopCat T).obj W := ⟨hW.nonempty.some, hW.nonempty.some_mem⟩
    let v : (Opens.toTopCat T).obj V := ⟨w.1, h w.2⟩
    refine ⟨fun f g hfg => ?_, fun g => ⟨ofSec (constHom V (toSec g w)), ?_⟩⟩
    · have hw : toSec f v = toSec g v := by
        rw [← toSec_restrict h f w, ← toSec_restrict h g w, hfg]
      refine sec_ext fun x => ?_
      rw [apply_eq_of_isPreconnected hV.isPreconnected (toSec f) x v,
        apply_eq_of_isPreconnected hV.isPreconnected (toSec g) x v, hw]
    · exact sec_ext fun x => apply_eq_of_isPreconnected hW.isPreconnected (toSec g) w x
  exact NatIso.isIso_of_isIso_app _

/-- The *constant local system* with fibre `Y` over a preirreducible space `T` (every nonempty
open is connected): `Z(V)(S)` is the set of locally constant maps `V → Hom(S, Y)`, represented by
`Y` on nonempty opens and by the terminal object `P` on `∅`; all restrictions between nonempty
opens are isomorphisms. -/
def constant (T : TopCat.{0}) [PreirreducibleSpace T] (Y : C) {P : C} (hP : IsTerminal P) :
    LocalSystemOf C T where
  functor := constFunctor T Y
  isLocallyConstant t := by
    refine ⟨⊤, trivial, fun V _ => ?_, fun W V h _ hW hV => isIso_restrict Y h hW hV⟩
    rcases (V : Set T).eq_empty_or_nonempty with hV | hV
    · exact (reprEmpty Y hP hV).isRepresentable
    · refine (reprConnected Y (V := V) ⟨hV, ?_⟩).isRepresentable
      exact ((PreirreducibleSpace.isPreirreducible_univ (X := T)).open_subset V.isOpen
        (Set.subset_univ _)).isPreconnected

/-- A nonempty open set of the Sierpiński space contains `True`. -/
theorem true_mem_of_isOpen {u : Set Prop} (hu : IsOpen u) (hne : u.Nonempty) : True ∈ u := by
  obtain ⟨p, hp⟩ := hne
  by_cases h : p
  · exact eq_true h ▸ hp
  · have hmem : u ∈ 𝓝 False := hu.mem_nhds (eq_false h ▸ hp)
    rw [nhds_false, Filter.mem_top] at hmem
    exact hmem ▸ Set.mem_univ _

/-- The Sierpiński space is preirreducible (every nonempty open contains `True`). -/
instance preirreducibleSpace_sierpinski : PreirreducibleSpace (TopCat.of Prop) where
  isPreirreducible_univ u v hu hv hu' hv' :=
    ⟨True, trivial, true_mem_of_isOpen hu (by simpa using hu'),
      true_mem_of_isOpen hv (by simpa using hv')⟩

/-- The affine line `𝔸¹_ℂ = Spec ℂ[X]` as a `ℂ`-scheme. -/
def affineLine : Over (AlgebraicGeometry.Spec (.of ℂ)) :=
  Over.mk (AlgebraicGeometry.Spec.map (CommRingCat.ofHom (algebraMap ℂ (Polynomial ℂ))))

/-- The constant local system of schemes with fibre the affine line `𝔸¹_ℂ` over the Sierpiński
space: `Z(V)(S)` is the set of locally constant maps `V → 𝔸¹(S)`, so `Z(V) = 𝔸¹_ℂ` on the two
nonempty opens `{True}` and `univ`, `Z(∅) = Spec ℂ`, and `Z(univ) → Z({True})` is the identity of
`𝔸¹_ℂ`. Simpson's local system of schemes (simpson-moduli-ii §6, p. 12) in its basic case, the
constant one. -/
def constA1Sierpinski :
    LocalSystemOf (Over (AlgebraicGeometry.Spec (.of ℂ))) (TopCat.of Prop) :=
  constant (TopCat.of Prop) affineLine Over.mkIdTerminal

section Analytification

variable {An : Type*} [Category.{0} An]

/-- Over a preirreducible space a nonempty open is connected. -/
theorem isConnected_of_nonempty [PreirreducibleSpace T] {V : Opens T}
    (hV : (V : Set T).Nonempty) : IsConnected (V : Set T) :=
  ⟨hV, ((PreirreducibleSpace.isPreirreducible_univ (X := T)).open_subset V.isOpen
    (Set.subset_univ _)).isPreconnected⟩

/-- The pull-back action of the constant system is precomposition. -/
theorem toSec_map {Y : C} {V : Opens T} {S S' : C} (f : S ⟶ S')
    (s : (sectionsAt (constFunctor T Y) V).obj (op S')) (x : (Opens.toTopCat T).obj V) :
    toSec ((sectionsAt (constFunctor T Y) V).map f.op s) x = f ≫ toSec s x :=
  rfl

/-- The section `e(f)` is `f` followed by the universal section. -/
theorem toSec_homEquiv {Y Y' : C} {V : Opens T}
    (e : (sectionsAt (constFunctor T Y) V).RepresentableBy Y') {S : C} (f : S ⟶ Y')
    (x : (Opens.toTopCat T).obj V) :
    toSec (e.homEquiv f) x = f ≫ toSec (e.homEquiv (𝟙 Y')) x := by
  rw [← toSec_map, ← e.homEquiv_comp, Category.comp_id]

/-- The morphism `Y' ⟶ Y` of a representation of `Z(V)` by `Y'`, on a nonempty `V`: the
value of the universal section at a point. -/
def reprMor {Y Y' : C} {V : Opens T} (hV : (V : Set T).Nonempty)
    (e : (sectionsAt (constFunctor T Y) V).RepresentableBy Y') : Y' ⟶ Y :=
  toSec (e.homEquiv (𝟙 Y')) (⟨hV.some, hV.some_mem⟩ : (Opens.toTopCat T).obj V)

/-- On a connected open, the morphism `Y' ⟶ Y` of a representation is an isomorphism. -/
theorem isIso_reprMor {Y Y' : C} {V : Opens T} (hV : IsConnected (V : Set T))
    (e : (sectionsAt (constFunctor T Y) V).RepresentableBy Y') :
    IsIso (reprMor hV.nonempty e) := by
  refine isIso_of_yoneda_map_bijective _ fun S => ?_
  have hfun : (fun f : S ⟶ Y' => f ≫ reprMor hV.nonempty e) =
      (reprConnected Y hV).homEquiv.symm ∘ e.homEquiv := by
    funext f
    exact (toSec_homEquiv e f _).symm
  rw [hfun]
  exact (reprConnected Y hV).homEquiv.symm.bijective.comp e.homEquiv.bijective

/-- On a connected open, `Z^an(V)` is represented by `an(Y')` through `an(m)`. -/
def reprAnConnected (an : C ⥤ An) {Y Y' : C} {V : Opens T} (hV : IsConnected (V : Set T))
    (e : (sectionsAt (constFunctor T Y) V).RepresentableBy Y') :
    (sectionsAt (constFunctor T (an.obj Y)) V).RepresentableBy (an.obj Y') :=
  haveI := isIso_reprMor hV e
  { homEquiv :=
      { toFun ψ := ofSec (constHom V (ψ ≫ an.map (reprMor hV.nonempty e)))
        invFun s := toSec s
          (⟨hV.nonempty.some, hV.nonempty.some_mem⟩ : (Opens.toTopCat T).obj V) ≫
          inv (an.map (reprMor hV.nonempty e))
        left_inv ψ := by
          change (ψ ≫ an.map (reprMor hV.nonempty e)) ≫ inv _ = ψ
          rw [Category.assoc, IsIso.hom_inv_id, Category.comp_id]
        right_inv s := sec_ext fun x => by
          refine (Category.assoc _ _ _).trans ?_
          rw [IsIso.inv_hom_id]
          exact (Category.comp_id _).trans
            (apply_eq_of_isPreconnected hV.isPreconnected (toSec s) _ x) }
    homEquiv_comp _ _ := sec_ext fun _ => Category.assoc _ _ _ }

/-- A representation of the empty-open sections forces a terminal object. -/
def isTerminalOfEmpty {Y Y' : C} {V : Opens T} (hV : (V : Set T) = ∅)
    (e : (sectionsAt (constFunctor T Y) V).RepresentableBy Y') : IsTerminal Y' :=
  IsTerminal.ofUniqueHom (fun _ => e.homEquiv.symm (ofSec (emptyHom hV _)))
    fun _ _ => e.homEquiv.injective
      (sec_ext fun x => absurd x.2 (by rw [← SetLike.mem_coe, hV]; exact id))

open Classical in
/-- `Z^an(V)` represented by `an(Y')`, for any representation of `Z(V)` by `Y'`. -/
def reprAn [PreirreducibleSpace T] (an : C ⥤ An)
    (han : ∀ {P : C}, IsTerminal P → IsTerminal (an.obj P)) {Y Y' : C} {V : Opens T}
    (e : (sectionsAt (constFunctor T Y) V).RepresentableBy Y') :
    (sectionsAt (constFunctor T (an.obj Y)) V).RepresentableBy (an.obj Y') :=
  if hV : (V : Set T).Nonempty then reprAnConnected an (isConnected_of_nonempty hV) e
  else reprEmpty (an.obj Y) (han (isTerminalOfEmpty (Set.not_nonempty_iff_eq_empty.1 hV) e))
    (Set.not_nonempty_iff_eq_empty.1 hV)

/-- On a nonempty open, `reprAn` sends `ψ` to the constant section `ψ ≫ an(m)`. -/
theorem toSec_reprAn_homEquiv [PreirreducibleSpace T] (an : C ⥤ An)
    (han : ∀ {P : C}, IsTerminal P → IsTerminal (an.obj P)) {Y Y' : C} {V : Opens T}
    (hV : (V : Set T).Nonempty) (e : (sectionsAt (constFunctor T Y) V).RepresentableBy Y')
    {S : An} (ψ : S ⟶ an.obj Y') (x : (Opens.toTopCat T).obj V) :
    toSec ((reprAn an han e).homEquiv ψ) x = ψ ≫ an.map (reprMor hV e) := by
  unfold reprAn
  rw [dif_pos hV]
  rfl

/-- The morphisms of representations are compatible with restriction. -/
theorem comp_reprMor {Y Y₁ Y₂ : C} {W V : Opens T} (h : W ≤ V) (hW : (W : Set T).Nonempty)
    (hV : IsConnected (V : Set T))
    (eV : (sectionsAt (constFunctor T Y) V).RepresentableBy Y₁)
    (eW : (sectionsAt (constFunctor T Y) W).RepresentableBy Y₂) :
    eW.homEquiv.symm ((restrictAt (constFunctor T Y) h).app (op Y₁) (eV.homEquiv (𝟙 Y₁))) ≫
      reprMor hW eW = reprMor hV.nonempty eV := by
  have hk := (toSec_homEquiv eW (eW.homEquiv.symm
    ((restrictAt (constFunctor T Y) h).app (op Y₁) (eV.homEquiv (𝟙 Y₁))))
    (⟨hW.some, hW.some_mem⟩ : (Opens.toTopCat T).obj W)).symm
  refine hk.trans ((congrArg (fun s => toSec s _) (Equiv.apply_symm_apply _ _)).trans ?_)
  exact apply_eq_of_isPreconnected hV.isPreconnected _ _ _

/-- The *analytification of a constant local system*: along a functor `an` preserving terminal
objects, the constant local system with fibre `Y` over a preirreducible space has as `Z^an` the
constant local system with fibre `an(Y)`. -/
def constantAnalytification (T : TopCat.{0}) [PreirreducibleSpace T] (an : C ⥤ An)
    (han : ∀ {P : C}, IsTerminal P → IsTerminal (an.obj P)) (Y : C) {P : C}
    (hP : IsTerminal P) : (constant T Y hP).Analytification an where
  toLocalSystemOf := constant T (an.obj Y) (han hP)
  repr e := reprAn an han e
  repr_restrict := by
    intro W V h Y₁ Y₂ eV eW
    rcases (W : Set T).eq_empty_or_nonempty with hW | hW
    · exact sec_ext fun x => absurd x.2 (by rw [← SetLike.mem_coe, hW]; exact id)
    · have hV : (V : Set T).Nonempty := hW.mono fun _ hx => h hx
      refine sec_ext fun x => (toSec_restrict (Y := an.obj Y) h _ x).trans ?_
      refine (toSec_reprAn_homEquiv an han hV eV _ _).trans
        (Eq.trans ?_ (toSec_reprAn_homEquiv an han hW eW _ _).symm)
      exact (Category.id_comp _).trans
        ((congrArg an.map (comp_reprMor h hW (isConnected_of_nonempty hV) eV eW)).symm.trans
          (an.map_comp _ _))

/-- The *`ℂ`-points functor* `X ↦ X(ℂ) = Hom_{Spec ℂ}(Spec ℂ, X)` on `ℂ`-schemes: the underlying
set of the analytification `X^an`. -/
abbrev complexPoints : Over (AlgebraicGeometry.Spec (.of ℂ)) ⥤ Type :=
  coyoneda.obj (op (Over.mk (𝟙 (AlgebraicGeometry.Spec (.of ℂ)))))

end Analytification

/-- The analytification `Z^an` of the constant local system `Z` of schemes with fibre `𝔸¹_ℂ` over
the Sierpiński space, along the `ℂ`-points functor `X ↦ X(ℂ)` (the underlying set of `X^an`):
`Z^an` is the constant local system with fibre `𝔸¹(ℂ)`, `Z^an(V)` is represented by `an(Y)`
whenever `Z(V)` is represented by `Y`, and its restriction `Z^an(univ) → Z^an({True})` is `an` of
the identity of `𝔸¹_ℂ`. The target category is `Type` (point sets), not complex analytic spaces,
which Mathlib lacks. Simpson's associated local system (simpson-moduli-ii §6, p. 13), for the
constant local system. -/
def constA1An : constA1Sierpinski.Analytification complexPoints :=
  constantAnalytification (TopCat.of Prop) complexPoints
    (fun hP => IsTerminal.isTerminalObj complexPoints _ hP) affineLine Over.mkIdTerminal

section AffineSpaces

/-- The affine spaces `𝔸ⁿ_ℂ`, indexed by their dimension. -/
structure AffineSpaceC where
  /-- The dimension `n` of `𝔸ⁿ_ℂ`. -/
  dim : ℕ

/-- The category of affine spaces `𝔸ⁿ_ℂ` over `ℂ`: a morphism `𝔸ᵐ → 𝔸ⁿ` is a `ℂ`-algebra map
`ℂ[y₁, …, yₙ] → ℂ[x₁, …, xₘ]` (the full subcategory of `ℂ`-schemes on the `𝔸ⁿ_ℂ`). -/
instance : Category.{0} AffineSpaceC where
  Hom X Y := MvPolynomial (Fin Y.dim) ℂ →ₐ[ℂ] MvPolynomial (Fin X.dim) ℂ
  id _ := AlgHom.id ℂ _
  comp f g := f.comp g

/-- A morphism of affine spaces as its comorphism of polynomial algebras. -/
def AffineSpaceC.comorph {X Y : AffineSpaceC} (f : X ⟶ Y) :
    MvPolynomial (Fin Y.dim) ℂ →ₐ[ℂ] MvPolynomial (Fin X.dim) ℂ := f

/-- The spaces `ℂⁿ`, indexed by their dimension. -/
structure ComplexSpaceC where
  /-- The dimension `n` of `ℂⁿ`. -/
  dim : ℕ

/-- The category of the complex spaces `ℂⁿ` with holomorphic maps (analytic on all of `ℂᵐ`), a
full subcategory of complex analytic spaces. -/
instance : Category.{0} ComplexSpaceC where
  Hom X Y := {f : (Fin X.dim → ℂ) → (Fin Y.dim → ℂ) // AnalyticOnNhd ℂ f Set.univ}
  id _ := ⟨fun z => z, analyticOnNhd_id⟩
  comp f g := ⟨g.1 ∘ f.1, g.2.comp f.2 (Set.mapsTo_univ _ _)⟩

/-- The underlying map `ℂᵐ → ℂⁿ` of a holomorphic map. -/
def ComplexSpaceC.toFun {X Y : ComplexSpaceC} (f : X ⟶ Y) :
    (Fin X.dim → ℂ) → (Fin Y.dim → ℂ) := f.1

/-- Holomorphic maps agree if their underlying maps do. -/
theorem ComplexSpaceC.hom_ext {X Y : ComplexSpaceC} {f g : X ⟶ Y}
    (h : ComplexSpaceC.toFun f = ComplexSpaceC.toFun g) : f = g :=
  Subtype.ext h

/-- The polynomial map `ℂᵐ → ℂⁿ`, `z ↦ (ψ(y_j)(z))_j`, of a comorphism `ψ`. -/
def polyMap {m n : ℕ} (ψ : MvPolynomial (Fin n) ℂ →ₐ[ℂ] MvPolynomial (Fin m) ℂ)
    (z : Fin m → ℂ) : Fin n → ℂ :=
  fun j => MvPolynomial.eval z (ψ (MvPolynomial.X j))

/-- A polynomial map is holomorphic. -/
theorem analyticOnNhd_polyMap {m n : ℕ}
    (ψ : MvPolynomial (Fin n) ℂ →ₐ[ℂ] MvPolynomial (Fin m) ℂ) :
    AnalyticOnNhd ℂ (polyMap ψ) Set.univ :=
  AnalyticOnNhd.pi fun j => AnalyticOnNhd.eval_mvPolynomial (ψ (MvPolynomial.X j))

/-- Evaluating `ψ(p)` at `z` is evaluating `p` at the image point `polyMap ψ z`. -/
theorem eval_comorph {m n : ℕ} (ψ : MvPolynomial (Fin n) ℂ →ₐ[ℂ] MvPolynomial (Fin m) ℂ)
    (z : Fin m → ℂ) (p : MvPolynomial (Fin n) ℂ) :
    MvPolynomial.eval z (ψ p) = MvPolynomial.eval (polyMap ψ z) p := by
  have h : (MvPolynomial.aeval z).comp ψ = MvPolynomial.aeval (polyMap ψ z) :=
    MvPolynomial.algHom_ext fun j => by
      simp only [AlgHom.comp_apply, MvPolynomial.aeval_X]
      rfl
  exact congrArg (fun φ : MvPolynomial (Fin n) ℂ →ₐ[ℂ] ℂ => φ p) h

/-- The *analytification of affine spaces*: `𝔸ⁿ_ℂ ↦ ℂⁿ`, and a morphism given by polynomials to
the holomorphic polynomial map `ℂᵐ → ℂⁿ` (on `ℂ`-points). -/
def analytifyAffine : AffineSpaceC ⥤ ComplexSpaceC where
  obj X := ⟨X.dim⟩
  map ψ := ⟨polyMap (AffineSpaceC.comorph ψ), analyticOnNhd_polyMap _⟩
  map_id X := ComplexSpaceC.hom_ext (funext fun z => funext fun j => by
    change MvPolynomial.eval z (MvPolynomial.X j : MvPolynomial (Fin X.dim) ℂ) = z j
    exact MvPolynomial.eval_X (R := ℂ) (f := z) (n := j))
  map_comp f g := ComplexSpaceC.hom_ext (funext fun z => funext fun j =>
    eval_comorph (AffineSpaceC.comorph f) z (AffineSpaceC.comorph g (MvPolynomial.X j)))

/-- The point `𝔸⁰_ℂ = Spec ℂ` is terminal among affine spaces. -/
def affineSpaceCIsTerminal : IsTerminal (⟨0⟩ : AffineSpaceC) :=
  IsTerminal.ofUniqueHom (fun X => (MvPolynomial.aeval Fin.elim0 :
      MvPolynomial (Fin 0) ℂ →ₐ[ℂ] MvPolynomial (Fin X.dim) ℂ))
    fun _ _ => MvPolynomial.algHom_ext fun i => i.elim0

/-- The point `ℂ⁰` is terminal among the spaces `ℂⁿ`. -/
def complexSpaceCIsTerminal : IsTerminal (⟨0⟩ : ComplexSpaceC) :=
  IsTerminal.ofUniqueHom
    (fun _ => ⟨fun _ => Fin.elim0, analyticOnNhd_const⟩)
    fun _ _ => ComplexSpaceC.hom_ext (funext fun _ => funext fun i => i.elim0)

/-- Analytification sends terminal affine spaces to terminal ones. -/
def analytifyAffine_isTerminal {P : AffineSpaceC} (hP : IsTerminal P) :
    IsTerminal (analytifyAffine.obj P) :=
  complexSpaceCIsTerminal.ofIso
    (analytifyAffine.mapIso (hP.uniqueUpToIso affineSpaceCIsTerminal)).symm

end AffineSpaces

/-- The constant local system of schemes with fibre the affine line `𝔸¹_ℂ` over the Sierpiński
space, in the category of affine spaces `𝔸ⁿ_ℂ`: `Z(V) = 𝔸¹_ℂ` on the nonempty opens and
`Z(∅) = 𝔸⁰_ℂ = Spec ℂ`. -/
def affineA1Sierpinski : LocalSystemOf AffineSpaceC (TopCat.of Prop) :=
  constant (TopCat.of Prop) ⟨1⟩ affineSpaceCIsTerminal

/-- The *analytification* `Z^an` of the constant local system `Z` with fibre `𝔸¹_ℂ` over the
Sierpiński space, along the analytification `𝔸ⁿ_ℂ ↦ ℂⁿ` into complex spaces with holomorphic
maps: `Z^an` is the constant local system of complex analytic spaces with fibre
`(𝔸¹_ℂ)^an = ℂ`, `Z^an(V)` is represented by `an(Y)` whenever `Z(V)` is represented by `Y`, and
its restrictions are `an` of those of `Z`. Simpson's associated local system `Z^an`
(simpson-moduli-ii §6, p. 13), for the constant local system. -/
def affineA1An : affineA1Sierpinski.Analytification analytifyAffine :=
  constantAnalytification (TopCat.of Prop) analytifyAffine analytifyAffine_isTerminal ⟨1⟩
    affineSpaceCIsTerminal

end RT.Witnesses.RepresentationTheory.GeometricLanglands.NonabelianHodge.Moduli
