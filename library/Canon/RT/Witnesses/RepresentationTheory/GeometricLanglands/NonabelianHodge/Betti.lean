import Canon.RepresentationTheory.GeometricLanglands.NonabelianHodge.Betti
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.AlgebraicTopology.FundamentalGroupoid.InducedMaps
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

open CategoryTheory Limits Opposite TopologicalSpace Topology

noncomputable section

namespace RT.Witnesses.RepresentationTheory.GeometricLanglands.NonabelianHodge.Betti

open TopCat TopCat.LocalSystemOf AlgebraicGeometry

universe u

section Constant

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

/-- Over a preirreducible space a nonempty open is connected. -/
theorem isConnected_of_nonempty [PreirreducibleSpace T] {V : Opens T}
    (hV : (V : Set T).Nonempty) : IsConnected (V : Set T) :=
  ⟨hV, ((PreirreducibleSpace.isPreirreducible_univ (X := T)).open_subset V.isOpen
    (Set.subset_univ _)).isPreconnected⟩

/-- The constant local system with fibre `Y` over a preirreducible space `T`:
`Z(V)(S)` is the set of locally constant maps `V → Hom(S, Y)`. -/
def constant (T : TopCat.{0}) [PreirreducibleSpace T] (Y : C) {P : C} (hP : IsTerminal P) :
    LocalSystemOf C T where
  functor := constFunctor T Y
  isLocallyConstant t := by
    refine ⟨⊤, trivial, fun V _ => ?_, fun W V h _ hW hV => isIso_restrict Y h hW hV⟩
    rcases (V : Set T).eq_empty_or_nonempty with hV | hV
    · exact (reprEmpty Y hP hV).isRepresentable
    · exact (reprConnected Y (isConnected_of_nonempty hV)).isRepresentable

/-- Over a preirreducible space, the constant local system is a product over the whole space:
every germ map `Z(⊤) → Z_t` is a bijection, naturally in `S`. -/
theorem constant_isTrivialOn_top (T : TopCat.{0}) [PreirreducibleSpace T] (Y : C) {P : C}
    (hP : IsTerminal P) : (constant T Y hP).IsTrivialOn ⊤ := by
  refine ⟨fun t ht => ?_⟩
  have hT : IsConnected ((⊤ : Opens T) : Set T) := isConnected_of_nonempty ⟨t, ht⟩
  have happ : ∀ S : Cᵒᵖ, IsIso (((constant T Y hP).germ ⊤ t ht).app S) := by
    rintro ⟨S⟩
    rw [isIso_iff_bijective]
    let F : T.Presheaf (Type) := (sheafToPresheaf _ _).obj ((constFunctor T Y).obj (op S))
    let pt : (Opens.toTopCat T).obj ⊤ := ⟨t, ht⟩
    refine ⟨fun f g hfg => ?_, fun x => ?_⟩
    · obtain ⟨W, hW, iU, iV, e⟩ := Presheaf.germ_eq F t ht ht f g hfg
      have hpt : toSec (Y := Y) f pt = toSec (Y := Y) g pt :=
        (toSec_restrict (Y := Y) iU.le f ⟨t, hW⟩).symm.trans
          ((congrArg (fun s => toSec (Y := Y) s ⟨t, hW⟩) e).trans
            (toSec_restrict (Y := Y) iV.le g ⟨t, hW⟩))
      refine sec_ext fun x => ?_
      rw [apply_eq_of_isPreconnected hT.isPreconnected (toSec f) x pt,
        apply_eq_of_isPreconnected hT.isPreconnected (toSec g) x pt, hpt]
    · obtain ⟨U, hU, s, rfl⟩ := Presheaf.exists_germ_eq F x
      have hUc : IsConnected (U : Set T) := isConnected_of_nonempty ⟨t, hU⟩
      let c : F.obj (op ⊤) := ofSec (Y := Y) (constHom ⊤ (toSec (Y := Y) s ⟨t, hU⟩))
      refine ⟨c, ?_⟩
      change Presheaf.germ F ⊤ t ht c = Presheaf.germ F U t hU s
      rw [← Presheaf.germ_res_apply F (homOfLE le_top) t hU c]
      congr 1
      exact sec_ext fun x =>
        apply_eq_of_isPreconnected hUc.isPreconnected (toSec (Y := Y) s) ⟨t, hU⟩ x
  exact NatIso.isIso_of_isIso_app _

end Constant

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

/-- The constant local system of `ℂ`-schemes with fibre the affine line `𝔸¹_ℂ` over the
Sierpiński space: `Z(V)(S)` is the set of locally constant maps `V → 𝔸¹(S)`, so `Z(V) = 𝔸¹_ℂ`
on the nonempty opens `{True}` and `univ`, and `Z(∅) = Spec ℂ`. -/
def constA1Sierpinski :
    LocalSystemOf (Over (AlgebraicGeometry.Spec (.of ℂ))) (TopCat.of Prop) :=
  constant (TopCat.of Prop) affineLine Over.mkIdTerminal

/-- The constant local system of schemes with fibre `𝔸¹_ℂ` over the Sierpiński space is a
product over the whole (nonempty) space, Simpson's local product `U × Z` with `U = ⊤` and
`Z = 𝔸¹_ℂ`: at both points the germ map `Z(⊤) → Z_t` is an isomorphism. Its connection is
then the identity `𝔸¹_ℂ = Z_False ≅ Z(⊤) ≅ Z_True = 𝔸¹_ℂ`. -/
theorem constA1Sierpinski_isTrivialOn_top : constA1Sierpinski.IsTrivialOn ⊤ :=
  constant_isTrivialOn_top _ _ _

section Square

/-- A permutation `σ` of the indices reindexes the product `∏ᶜ (fun _ => A)`: the factor
at `j` of the image is the factor at `σ⁻¹ j`, so the factor at `i` moves to `σ i`. -/
def reindexIso {C : Type*} [Category C] {I : Type*} (A : C) [HasProduct fun _ : I => A]
    (σ : Equiv.Perm I) : (∏ᶜ fun _ : I => A) ≅ ∏ᶜ fun _ : I => A where
  hom := Pi.lift fun j => Pi.π (fun _ : I => A) (σ.symm j)
  inv := Pi.lift fun j => Pi.π (fun _ : I => A) (σ j)
  hom_inv_id := Pi.hom_ext _ _ fun j => by simp
  inv_hom_id := Pi.hom_ext _ _ fun j => by simp

@[simp]
theorem reindexIso_hom_π {C : Type*} [Category C] {I : Type*} (A : C)
    [HasProduct fun _ : I => A] (σ : Equiv.Perm I) (j : I) :
    (reindexIso A σ).hom ≫ Pi.π (fun _ : I => A) j = Pi.π (fun _ : I => A) (σ.symm j) :=
  Pi.lift_π _ _

/-- Reindexing as a homomorphism `Perm I →* Aut (∏ᶜ (fun _ => A))`. -/
def reindexAut {C : Type*} [Category C] {I : Type*} (A : C) [HasProduct fun _ : I => A] :
    Equiv.Perm I →* Aut (∏ᶜ fun _ : I => A) where
  toFun := reindexIso A
  map_one' := Iso.ext (Pi.hom_ext _ _ fun j => by
    change _ = 𝟙 _ ≫ _
    rw [reindexIso_hom_π, Category.id_comp]
    rfl)
  map_mul' σ τ := Iso.ext (Pi.hom_ext _ _ fun j => by
    change _ = ((reindexIso A τ).hom ≫ (reindexIso A σ).hom) ≫ _
    rw [Category.assoc, reindexIso_hom_π, reindexIso_hom_π, reindexIso_hom_π]
    rfl)

theorem reindexAut_hom_π {C : Type*} [Category C] {I : Type*} (A : C)
    [HasProduct fun _ : I => A] (σ : Equiv.Perm I) (i : I) :
    (reindexAut A σ).hom ≫ Pi.π (fun _ : I => A) (σ i) = Pi.π (fun _ : I => A) i := by
  change (reindexIso A σ).hom ≫ _ = _
  simp

/-- The punctured plane `ℂ ∖ {0}`. -/
abbrev Punctured : Type := {z : ℂ // z ≠ 0}

/-- The squaring map `z ↦ z²` of the punctured plane. -/
def sq (z : Punctured) : Punctured := ⟨z.1 ^ 2, pow_ne_zero 2 z.2⟩

/-- `z ↦ z²` is a covering map of the punctured plane. -/
theorem isCoveringMap_sq : IsCoveringMap sq :=
  isCoveringMap_npow (𝕜 := ℂ) 2 (by norm_num)

/-- The base `S = ℂ ∖ {0}`, lifted to `Type 1`. -/
abbrev Base : TopCat.{1} := TopCat.of (ULift.{1} Punctured)

/-- The total space `X = (ℂ ∖ {0}) × (ℂ ∖ {0})`, lifted to `Type 1`. -/
abbrev Total : TopCat.{1} := TopCat.of (ULift.{1} (Punctured × Punctured))

/-- The family `f : (ℂ ∖ {0})² → ℂ ∖ {0}`, `(z, w) ↦ z²`. -/
def squareFamily : Total ⟶ Base :=
  TopCat.ofHom ⟨fun x => ⟨sq x.down.1⟩,
    continuous_uliftUp.comp (isCoveringMap_sq.continuous.comp
      (continuous_fst.comp continuous_uliftDown))⟩

/-- The base point `s = 1`. -/
def basePt : Base := ⟨⟨1, one_ne_zero⟩⟩

/-- The fibre `X_1 = {±1} × (ℂ ∖ {0})`. -/
abbrev Fib : Type 1 := {x : Total // squareFamily x = basePt}

/-- The `z`-coordinate of a point of the fibre, a point of the discrete fibre of `sq`. -/
def fibPt (x : Fib) : sq ⁻¹' {basePt.down} := ⟨x.1.down.1, congrArg ULift.down x.2⟩

theorem continuous_fibPt : Continuous fibPt :=
  (continuous_fst.comp (continuous_uliftDown.comp continuous_subtype_val)).subtype_mk _

instance : DiscreteTopology (sq ⁻¹' {basePt.down}) :=
  (isCoveringMap_sq basePt.down).discreteTopology_fiber

/-- A permutation of `sq⁻¹(1) = {±1}` moves the `z`-coordinate of a fibre point. -/
def fibAct (σ : Equiv.Perm (sq ⁻¹' {basePt.down})) (x : Fib) : Fib :=
  ⟨⟨((σ (fibPt x)).1, x.1.down.2)⟩, ULift.ext _ _ (σ (fibPt x)).2⟩

theorem continuous_fibAct (σ : Equiv.Perm (sq ⁻¹' {basePt.down})) : Continuous (fibAct σ) :=
  ((continuous_uliftUp.comp ((continuous_subtype_val.comp
    ((continuous_of_discreteTopology (f := σ)).comp continuous_fibPt)).prodMk
      (continuous_snd.comp (continuous_uliftDown.comp continuous_subtype_val))))).subtype_mk _

theorem fibPt_fibAct (σ : Equiv.Perm (sq ⁻¹' {basePt.down})) (x : Fib) :
    fibPt (fibAct σ x) = σ (fibPt x) := rfl

theorem fibAct_mul (σ τ : Equiv.Perm (sq ⁻¹' {basePt.down})) (x : Fib) :
    fibAct (σ * τ) x = fibAct σ (fibAct τ x) := rfl

theorem fibAct_one (x : Fib) : fibAct 1 x = x := rfl

/-- The action of permutations of `{±1}` on the connected components of the fibre. -/
def componentPerm : Equiv.Perm (sq ⁻¹' {basePt.down}) →* Equiv.Perm (ConnectedComponents Fib) where
  toFun σ :=
    { toFun := (continuous_fibAct σ).connectedComponentsMap
      invFun := (continuous_fibAct σ⁻¹).connectedComponentsMap
      left_inv c := by
        obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
        simp only [Continuous.connectedComponentsMap_mk, ← fibAct_mul, inv_mul_cancel,
          fibAct_one]
      right_inv c := by
        obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
        simp only [Continuous.connectedComponentsMap_mk, ← fibAct_mul, mul_inv_cancel,
          fibAct_one] }
  map_one' := Equiv.ext fun c => by
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
    rfl
  map_mul' σ τ := Equiv.ext fun c => by
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
    rfl

/-- `π₁(S, 1) → π₁(ℂ ∖ {0}, 1)`, forgetting the universe lift. -/
def downπ : FundamentalGroup Base basePt →* FundamentalGroup Punctured basePt.down :=
  FundamentalGroup.map ⟨ULift.down, continuous_uliftDown⟩ basePt

/-- The monodromy permutation of the two components `{1} × ℂˣ`, `{-1} × ℂˣ` of the fibre:
Mathlib's monodromy of the covering `z ↦ z²` on `{±1}`, acting on the `z`-coordinate. -/
def squarePerm : FundamentalGroup Base basePt →* Equiv.Perm (ConnectedComponents Fib) :=
  componentPerm.comp ((isCoveringMap_sq.monodromyPerm basePt.down).comp downπ)

/-- The factors `M_B(X_i, 1) = Hom(π₁(ℂ ∖ {0}), GL₁ ℂ) = ℂˣ`, one per component. -/
abbrev squareFactors : ConnectedComponents Fib → Type := fun _ => ℂˣ

instance : Small.{0} (ConnectedComponents Fib) :=
  small_of_surjective ConnectedComponents.surjective_coe

instance : HasProduct squareFactors :=
  (Types.hasLimit_iff_small_sections _).2 <|
    small_of_injective (f := fun s (i : ConnectedComponents Fib) => s.1 ⟨i⟩) fun _ _ h =>
      Functor.sections_ext_iff.2 fun j => congrFun h j.as

/-- The lift of a loop `γ` at `1` along `z ↦ z²` from every point of `{±1}`. -/
def liftFam (γ : Path basePt basePt) (p : unitInterval × sq ⁻¹' {basePt.down}) : Punctured :=
  isCoveringMap_sq.liftPath (γ.map continuous_uliftDown) p.2.1
    (((γ.map continuous_uliftDown).source).trans p.2.2.symm) p.1

theorem continuous_liftFam (γ : Path basePt basePt) : Continuous (liftFam γ) :=
  continuous_prod_of_discrete_right.2 fun e =>
  (isCoveringMap_sq.liftPath (γ.map continuous_uliftDown) e.1
    (((γ.map continuous_uliftDown).source).trans e.2.symm)).continuous

/-- **The stalk of `M_B(X/S, 1)` at `s = 1` for `X = (ℂ ∖ {0})² → S = ℂ ∖ {0}`,
`(z, w) ↦ z²`.** The fibre `X_1 = {±1} × (ℂ ∖ {0})` is disconnected with the two components
`{±1} × (ℂ ∖ {0})`, each with `M_B = ℂˣ`, so the stalk is `ℂˣ × ℂˣ`. A loop `γ` permutes the
components by the monodromy of `z ↦ z²` (the lift `Φ(t, z, w) = (γ̃_z(t), w)`), and acts on
`ℂˣ × ℂˣ` by moving the factor of `X_i` to that of `γ · X_i` (the transport `X_i → γ · X_i` is
the identity in `w`, so it induces the identity of `ℂˣ`). -/
def squareFamilyStalk : RelativeBettiModuliStalk squareFamily basePt squareFactors where
  perm := squarePerm
  perm_isTransport γ :=
    ⟨⟨fun p => ⟨(liftFam γ (p.1, fibPt p.2), p.2.1.down.2)⟩, by
        refine continuous_uliftUp.comp (((continuous_liftFam γ).comp
          (continuous_fst.prodMk (continuous_fibPt.comp continuous_snd))).prodMk ?_)
        exact continuous_snd.comp (continuous_uliftDown.comp
          (continuous_subtype_val.comp continuous_snd))⟩,
      fibAct (isCoveringMap_sq.monodromyPerm basePt.down
        (downπ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)))),
      fun t z => ULift.ext _ _ (Subtype.ext (congrArg Subtype.val
        (congrFun (isCoveringMap_sq.liftPath_lifts _ _ _) t))),
      fun z => ULift.ext _ _ (Prod.ext (isCoveringMap_sq.liftPath_zero _ _ _) rfl),
      fun z => rfl, fun z => rfl⟩
  action := (reindexAut ℂˣ).comp squarePerm
  action_permutes γ i := ⟨Iso.refl _, by
    rw [Iso.refl_hom, Category.comp_id]
    exact reindexAut_hom_π _ _ _⟩

/-- The loop `t ↦ e^{2πit}` around `0` at `s = 1`. -/
def aroundZero : Path basePt basePt where
  toFun t := ⟨⟨Complex.exp (2 * Real.pi * Complex.I * (t : ℝ)), Complex.exp_ne_zero _⟩⟩
  continuous_toFun := continuous_uliftUp.comp (Continuous.subtype_mk (by fun_prop) _)
  source' := ULift.ext _ _ (Subtype.ext (by simp [basePt]))
  target' := ULift.ext _ _ (Subtype.ext (by simp [basePt]))

/-- The half loop `t ↦ e^{πit}`, the lift of `aroundZero` from `1` along `z ↦ z²`. -/
def halfAround (t : unitInterval) : Punctured :=
  ⟨Complex.exp (Real.pi * Complex.I * (t : ℝ)), Complex.exp_ne_zero _⟩

theorem halfAround_eq_liftPath (e : sq ⁻¹' {basePt.down}) (he : e.1 = ⟨1, one_ne_zero⟩) :
    halfAround = isCoveringMap_sq.liftPath (aroundZero.map continuous_uliftDown) e.1
      (((aroundZero.map continuous_uliftDown).source).trans e.2.symm) := by
  refine (isCoveringMap_sq.eq_liftPath_iff _).2 ⟨?_, funext fun t => ?_, ?_⟩
  · exact Continuous.subtype_mk (by fun_prop) _
  · refine Subtype.ext ?_
    change Complex.exp (Real.pi * Complex.I * (t : ℝ)) ^ 2 =
      Complex.exp (2 * Real.pi * Complex.I * (t : ℝ))
    rw [← Complex.exp_nat_mul]
    ring_nf
  · rw [he]
    exact Subtype.ext (by simp [halfAround])

/-- The monodromy of `(z, w) ↦ z²` around `0` swaps the two components `{1} × ℂˣ` and
`{-1} × ℂˣ` of the fibre: the permutation `squarePerm` is not trivial. -/
theorem squarePerm_aroundZero_ne_one :
    squarePerm (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk aroundZero)) ≠ 1 := by
  intro h
  let x : Fib := ⟨⟨(⟨1, one_ne_zero⟩, ⟨1, one_ne_zero⟩)⟩, ULift.ext _ _ (Subtype.ext (one_pow 2))⟩
  have hc := congrArg (fun σ => σ (ConnectedComponents.mk x)) h
  have hmem := ConnectedComponents.coe_eq_coe'.1 hc
  have hconst := isPreconnected_connectedComponent.constant continuous_fibPt.continuousOn hmem
    (mem_connectedComponent (x := x))
  have hv := congrArg (fun e => (e.1.1 : ℂ)) hconst
  change ((isCoveringMap_sq.liftPath (aroundZero.map continuous_uliftDown) (fibPt x).1
    (((aroundZero.map continuous_uliftDown).source).trans (fibPt x).2.symm) 1 : Punctured) :
      ℂ) = 1 at hv
  rw [← halfAround_eq_liftPath (fibPt x) rfl] at hv
  simp [halfAround, Complex.exp_pi_mul_I] at hv
  norm_num at hv

end Square

section CircleFamily

open Space

/-- The total space `X = (ℂ ∖ {0}) × S¹`. -/
def CTotal : TopCat.{0} := TopCat.of (Punctured × Circle)

/-- The base `S = ℂ ∖ {0}`. -/
def CBase : TopCat.{0} := TopCat.of Punctured

/-- The family `f : (ℂ ∖ {0}) × S¹ → ℂ ∖ {0}`, `(z, w) ↦ z²`. -/
def circleFamily : CTotal ⟶ CBase :=
  TopCat.ofHom ⟨fun x => sq x.1, isCoveringMap_sq.continuous.comp continuous_fst⟩

/-- The base point `s = 1`. -/
def cBasePt : CBase := (⟨1, one_ne_zero⟩ : Punctured)

/-- The fibre `X_1 = {±1} × S¹`. -/
abbrev CFib : Type := {x : CTotal // circleFamily x = cBasePt}

/-- The square roots `{±1}` of `1`, the discrete fibre of `z ↦ z²`. -/
abbrev Roots : Type := sq ⁻¹' {(⟨1, one_ne_zero⟩ : Punctured)}

instance discreteTopology_roots : DiscreteTopology Roots :=
  (isCoveringMap_sq _).discreteTopology_fiber

instance finite_roots : Finite Roots :=
  Finite.of_injective (β := ({1, -1} : Set ℂ))
    (fun z => ⟨z.1.1, by
      have h : (z.1.1 : ℂ) ^ 2 = 1 := congrArg Subtype.val z.2
      rcases mul_self_eq_one_iff.1 ((pow_two _).symm.trans h) with h | h
      · exact Or.inl h
      · exact Or.inr h⟩)
    fun _ _ h => Subtype.ext (Subtype.ext (Subtype.mk.inj h))

/-- The inclusion of the fibre into `(ℂ ∖ {0}) × S¹`. -/
theorem continuous_cFib_val : Continuous fun x : CFib => (x.1 : Punctured × Circle) :=
  continuous_subtype_val

/-- The `z`-coordinate of a point of the fibre, a square root of `1`. -/
def cRoot (x : CFib) : Roots := ⟨x.1.1, x.2⟩

theorem continuous_cRoot : Continuous cRoot :=
  (continuous_fst.comp continuous_cFib_val).subtype_mk _

/-- The component `{z} × S¹` of the fibre through the root `z`. -/
def cSec (z : Roots) : C(Circle, CFib) :=
  ⟨fun w => ⟨(z.1, w), z.2⟩, (continuous_const.prodMk continuous_id).subtype_mk _⟩

/-- The projection `X_1 → S¹`, `(z, w) ↦ w`. -/
def cProj : C(CFib, Circle) := ⟨fun x => x.1.2, continuous_snd.comp continuous_cFib_val⟩

/-- The `z`-coordinate is constant along a path in the fibre. -/
theorem cRoot_path {x y : CFib} (δ : Path x y) (t : unitInterval) : cRoot (δ t) = cRoot x :=
  (PreconnectedSpace.constant inferInstance (continuous_cRoot.comp δ.continuous)
    (x := t) (y := 0)).trans (congrArg cRoot δ.source)

/-- Every point of the fibre lies in the component of `(z, 1)`. -/
theorem mk_eq_mk_cSec (x : CFib) :
    ConnectedComponents.mk x = ConnectedComponents.mk (cSec (cRoot x) 1) := by
  rw [ConnectedComponents.coe_eq_coe']
  exact pathComponent_subset_component _
    ⟨(PathConnectedSpace.somePath (1 : Circle) (cProj x)).map (cSec (cRoot x)).continuous⟩

/-- A point of each connected component of the fibre. -/
def cRep : ConnectedComponents CFib → CFib :=
  Function.surjInv ConnectedComponents.surjective_coe

/-- The base points `x_i = (z_i, 1)` of the components `{z_i} × S¹`. -/
def cBase (i : ConnectedComponents CFib) : CFib := cSec (cRoot (cRep i)) 1

theorem cBase_spec (i : ConnectedComponents CFib) : ConnectedComponents.mk (cBase i) = i :=
  (mk_eq_mk_cSec (cRep i)).symm.trans (Function.surjInv_eq ConnectedComponents.surjective_coe i)

instance finite_components_cFib : Finite (ConnectedComponents CFib) :=
  Finite.of_surjective (fun z : Roots => ConnectedComponents.mk (cSec z 1)) fun i =>
    ⟨cRoot (cRep i), cBase_spec i⟩

/-- A loop in the fibre is the image of its `w`-coordinate under the section. -/
theorem cSec_map_cProj {x : CFib} (a : Path x x) :
    (a.map cProj.continuous).map (cSec (cRoot x)).continuous = a :=
  Path.ext (funext fun t => Subtype.ext (Prod.ext
    (congrArg Subtype.val (cRoot_path a t)).symm rfl))

/-- `π₁(X_i, x_i) ≅ π₁(S¹, 1)` by the projection `(z, w) ↦ w`, with inverse the section. -/
def cPi1 (i : ConnectedComponents CFib) :
    FundamentalGroup CFib (cBase i) ≃* FundamentalGroup Circle 1 :=
  MonoidHom.toMulEquiv (FundamentalGroup.map cProj (cBase i))
    (FundamentalGroup.map (cSec (cRoot (cRep i))) 1)
    (MonoidHom.ext fun a => by
      induction a using Path.Homotopic.Quotient.ind with
      | mk a => exact congrArg Path.Homotopic.Quotient.mk (cSec_map_cProj a))
    (MonoidHom.ext fun a => by
      induction a using Path.Homotopic.Quotient.ind with
      | mk a => rfl)

theorem cPi1_apply (i : ConnectedComponents CFib) (a : FundamentalGroup CFib (cBase i)) :
    cPi1 i a = FundamentalGroup.map cProj (cBase i) a := rfl

/-- `GL₁(A) ≅ Aˣ`, by the determinant. -/
def glOne (A : Type) [CommRing A] : Matrix.GeneralLinearGroup (Fin 1) A ≃* Aˣ where
  toFun := Matrix.GeneralLinearGroup.det
  invFun u := Units.map (Matrix.scalar (Fin 1) : A →+* Matrix (Fin 1) (Fin 1) A).toMonoidHom u
  left_inv g := Units.ext (Matrix.ext fun i j => by
    fin_cases i; fin_cases j; simp)
  right_inv u := Units.ext (by simp)
  map_mul' := map_mul _

theorem glOne_symm_apply (A : Type) [CommRing A] (u : Aˣ) (i j : Fin 1) :
    ((glOne A).symm u : Matrix (Fin 1) (Fin 1) A) i j = u := by
  fin_cases i; fin_cases j; rfl

/-- `GL₁` is commutative, so conjugation is trivial. -/
theorem glOne_conj (A : Type) [CommRing A] (g x : Matrix.GeneralLinearGroup (Fin 1) A) :
    g * x * g⁻¹ = x :=
  (glOne A).injective (by rw [map_mul, map_mul, map_inv]; exact mul_inv_cancel_comm _ _)

/-- The base ring `k = ℂ`. -/
abbrev kC : CommRingCat.{0} := CommRingCat.of ℂ

/-- The group algebra `ℂ[π₁(S¹, 1)^ab]`, the coordinate ring of `𝔾_m`. -/
abbrev circleAlg : CommAlgCat.{0} kC :=
  CommAlgCat.of kC (MonoidAlgebra kC (Abelianization (FundamentalGroup Circle 1)))

/-- `Hom(Γ, GL₁)` for `Γ ≅ π₁(S¹, 1)` is corepresented by `ℂ[π₁(S¹, 1)^ab]`: a representation
is a character of the abelianization. -/
def glOneCorep {Γ : Type} [Group Γ] (ε : Γ ≃* FundamentalGroup Circle 1) :
    (representations Γ (generalLinear (k := kC) 1)).CorepresentableBy circleAlg where
  homEquiv {A} :=
    { toFun φ := (glOne A).symm.toMonoidHom.comp
        ((((MonoidAlgebra.lift kC A _).symm φ.hom).toHomUnits.comp Abelianization.of).comp
          ε.toMonoidHom)
      invFun ρ := CommAlgCat.ofHom (MonoidAlgebra.lift kC A _ ((Units.coeHom A).comp
        (Abelianization.lift ((glOne A).toMonoidHom.comp
          ((show Γ →* Matrix.GeneralLinearGroup (Fin 1) A from ρ).comp ε.symm.toMonoidHom)))))
      left_inv φ := by
        refine CommAlgCat.hom_ext (MonoidAlgebra.algHom_ext (fun m => ?_) ?_)
        · obtain ⟨c, rfl⟩ : ∃ c, Abelianization.of c = m := QuotientGroup.mk_surjective m
          simp [Abelianization.lift_apply_of]
        · ext
      right_inv ρ := MonoidHom.ext fun γ => (glOne A).injective (Units.ext (by
        simp only [MonoidHom.comp_apply, CommAlgCat.hom_ofHom, Equiv.symm_apply_apply,
          MonoidHom.coe_toHomUnits, Abelianization.lift_apply_of, Units.coeHom_apply,
          MulEquiv.coe_toMonoidHom, MulEquiv.apply_symm_apply]
        exact congrArg (fun y => ((glOne A ((show Γ →* Matrix.GeneralLinearGroup (Fin 1) A from
          ρ) y) : (A : Type)ˣ) : (A : Type))) (ε.symm_apply_apply γ))) }
  homEquiv_comp g φ := MonoidHom.ext fun γ => Units.ext (Matrix.ext fun i j => by
    change Units.val ((glOne _).symm _) i j = g.hom (Units.val ((glOne _).symm _) i j)
    rw [glOne_symm_apply, glOne_symm_apply]
    rfl)

theorem glOneCorep_homEquiv_apply {Γ : Type} [Group Γ] (ε : Γ ≃* FundamentalGroup Circle 1)
    {A : CommAlgCat.{0} kC} (φ : circleAlg ⟶ A) (γ : Γ) :
    (show Γ →* Matrix.GeneralLinearGroup (Fin 1) A from (glOneCorep ε).homEquiv φ) γ =
      (glOne A).symm (((MonoidAlgebra.lift kC A _).symm φ.hom).toHomUnits
        (Abelianization.of (ε γ))) := rfl

/-- `GL₁` is commutative, so every function on `Hom(Γ, GL₁)` is conjugation-invariant. -/
theorem conjInvariants_glOneCorep {Γ : Type} [Group Γ] (ε : Γ ≃* FundamentalGroup Circle 1) :
    conjInvariants (glOneCorep ε) = ⊤ := by
  refine eq_top_iff.2 fun f _ => ?_
  simp only [conjInvariants, Algebra.mem_iInf, AlgHom.mem_equalizer]
  intro A g φ
  have : (conjAction Γ (generalLinear (k := kC) 1)).smul A g ((glOneCorep ε).homEquiv φ) =
      (glOneCorep ε).homEquiv φ :=
    MonoidHom.ext fun γ => glOne_conj A g _
  rw [this, Equiv.symm_apply_apply]

/-- The corepresentations `e i` of `Hom(π₁(X_i, x_i), GL₁)` by `ℂ[π₁(S¹, 1)^ab]`. -/
abbrev cCorep (i : ConnectedComponents CFib) :
    (representations (FundamentalGroup CFib (cBase i))
      (generalLinear (k := kC) 1)).CorepresentableBy circleAlg :=
  glOneCorep (cPi1 i)

/-- A `k`-algebra isomorphism `R ≅ S` as an isomorphism `Spec S ≅ Spec R` over `Spec k`. -/
def overSpecIso {R S : Type} [CommRing R] [CommRing S] [Algebra kC R] [Algebra kC S]
    (e : R ≃ₐ[kC] S) :
    Over.mk (Spec.map (CommRingCat.ofHom (algebraMap kC S))) ≅
      Over.mk (Spec.map (CommRingCat.ofHom (algebraMap kC R))) where
  hom := Over.homMk (Spec.map (CommRingCat.ofHom e.toRingHom)) (by
    change Spec.map _ ≫ Spec.map _ = Spec.map _
    rw [← Spec.map_comp]
    congr 1
    ext x
    exact e.commutes x)
  inv := Over.homMk (Spec.map (CommRingCat.ofHom e.symm.toRingHom)) (by
    change Spec.map _ ≫ Spec.map _ = Spec.map _
    rw [← Spec.map_comp]
    congr 1
    ext x
    exact e.symm.commutes x)
  hom_inv_id := Over.OverMorphism.ext (by
    change Spec.map _ ≫ Spec.map _ = 𝟙 _
    rw [← Spec.map_comp, ← Spec.map_id]
    congr 1
    ext x
    exact e.apply_symm_apply x)
  inv_hom_id := Over.OverMorphism.ext (by
    change Spec.map _ ≫ Spec.map _ = 𝟙 _
    rw [← Spec.map_comp, ← Spec.map_id]
    congr 1
    ext x
    exact e.symm_apply_apply x)

theorem overSpecIso_hom_left {R S : Type} [CommRing R] [CommRing S] [Algebra kC R]
    [Algebra kC S] (e : R ≃ₐ[kC] S) :
    (overSpecIso e).hom.left = Spec.map (CommRingCat.ofHom e.toRingHom) := rfl

theorem overSpecIso_inv_left {R S : Type} [CommRing R] [CommRing S] [Algebra kC R]
    [Algebra kC S] (e : R ≃ₐ[kC] S) :
    (overSpecIso e).inv.left = Spec.map (CommRingCat.ofHom e.symm.toRingHom) := rfl

/-- `ℂ[π₁(S¹)^ab] ≅ inv_{GL₁}`, every function being invariant. -/
def cInvEquiv (i : ConnectedComponents CFib) : circleAlg ≃ₐ[kC] conjInvariants (cCorep i) :=
  Subalgebra.topEquiv.symm.trans
    (Subalgebra.equivOfEq _ _ (conjInvariants_glOneCorep (cPi1 i)).symm)

/-- The factors `M_B(X_i, 1) → Spec ℂ`. -/
abbrev cFactor (i : ConnectedComponents CFib) : Over (Spec kC) :=
  Over.mk (Spec.map (CommRingCat.ofHom (algebraMap kC (conjInvariants (cCorep i)))))

/-- Each factor is `𝔾_m = Spec ℂ[π₁(S¹)^ab]`. -/
def cFactorIso (i : ConnectedComponents CFib) :
    cFactor i ≅ Over.mk (Spec.map (CommRingCat.ofHom (algebraMap kC circleAlg))) :=
  overSpecIso (cInvEquiv i)

/-- A permutation of the indices moves the factors of `∏ᶜ M`, through identifications
`φ i : M i ≅ A` of all factors with one object. -/
def transportAut {C : Type*} [Category C] {I : Type*} {M : I → C} {A : C}
    [HasProductsOfShape I C] (φ : ∀ i, M i ≅ A) : Equiv.Perm I →* Aut (∏ᶜ M) :=
  (Pi.mapIso φ).symm.conjAut.toMonoidHom.comp (reindexAut A)

theorem transportAut_apply {C : Type*} [Category C] {I : Type*} {M : I → C} {A : C}
    [HasProductsOfShape I C] (φ : ∀ i, M i ≅ A) (σ : Equiv.Perm I) :
    (transportAut φ σ : ∏ᶜ M ≅ ∏ᶜ M) = Pi.mapIso φ ≪≫ reindexIso A σ ≪≫ (Pi.mapIso φ).symm := by
  rw [transportAut, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, Iso.conjAut_apply]
  rfl

theorem transportAut_hom_π {C : Type*} [Category C] {I : Type*} {M : I → C} {A : C}
    [HasProductsOfShape I C] (φ : ∀ i, M i ≅ A) (σ : Equiv.Perm I) (i : I) :
    (transportAut φ σ).hom ≫ Pi.π M (σ i) = Pi.π M i ≫ (φ i).hom ≫ (φ (σ i)).inv := by
  rw [transportAut_apply]
  simp [Pi.mapIso_inv_π, reindexIso]

theorem transportAut_inv_π {C : Type*} [Category C] {I : Type*} {M : I → C} {A : C}
    [HasProductsOfShape I C] (φ : ∀ i, M i ≅ A) (σ : Equiv.Perm I) (i : I) :
    (transportAut φ σ).inv ≫ Pi.π M i = Pi.π M (σ i) ≫ (φ (σ i)).hom ≫ (φ i).inv := by
  rw [transportAut_apply]
  simp [Pi.mapIso_inv_π, reindexIso]

/-- A permutation of `{±1}` moves the `z`-coordinate of a fibre point. -/
def cFibAct (σ : Equiv.Perm Roots) (x : CFib) : CFib :=
  ⟨((σ (cRoot x)).1, x.1.2), (σ (cRoot x)).2⟩

theorem continuous_cFibAct (σ : Equiv.Perm Roots) : Continuous (cFibAct σ) :=
  ((continuous_subtype_val.comp ((continuous_of_discreteTopology (f := σ)).comp
    continuous_cRoot)).prodMk (continuous_snd.comp continuous_cFib_val)).subtype_mk _

/-- The action of permutations of `{±1}` on the components of the fibre. -/
def cComponentPerm : Equiv.Perm Roots →* Equiv.Perm (ConnectedComponents CFib) where
  toFun σ :=
    { toFun := (continuous_cFibAct σ).connectedComponentsMap
      invFun := (continuous_cFibAct σ⁻¹).connectedComponentsMap
      left_inv c := by
        obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
        simp only [Continuous.connectedComponentsMap_mk]
        exact congrArg _ (Subtype.ext (Prod.ext
          (congrArg Subtype.val (σ.symm_apply_apply (cRoot x))) rfl))
      right_inv c := by
        obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
        simp only [Continuous.connectedComponentsMap_mk]
        exact congrArg _ (Subtype.ext (Prod.ext
          (congrArg Subtype.val (σ.apply_symm_apply (cRoot x))) rfl)) }
  map_one' := Equiv.ext fun c => by
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
    rfl
  map_mul' σ τ := Equiv.ext fun c => by
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
    rfl

/-- The monodromy permutation of the two components `{1} × S¹`, `{-1} × S¹` of the fibre:
Mathlib's monodromy of the covering `z ↦ z²`, acting on the `z`-coordinate. -/
def cPerm : FundamentalGroup CBase cBasePt →* Equiv.Perm (ConnectedComponents CFib) :=
  cComponentPerm.comp (isCoveringMap_sq.monodromyPerm (⟨1, one_ne_zero⟩ : Punctured))

/-- A loop in the base as a map into `ℂ ∖ {0}`. -/
def cPathP (γ : Path cBasePt cBasePt) : C(unitInterval, Punctured) := γ.toContinuousMap

/-- The lift of a loop `γ` at `1` along `z ↦ z²` from each root. -/
def cLiftFam (γ : Path cBasePt cBasePt) (p : unitInterval × Roots) : Punctured :=
  isCoveringMap_sq.liftPath (cPathP γ) p.2.1 (γ.source.trans p.2.2.symm) p.1

theorem continuous_cLiftFam (γ : Path cBasePt cBasePt) : Continuous (cLiftFam γ) :=
  continuous_prod_of_discrete_right.2 fun e =>
    (isCoveringMap_sq.liftPath (cPathP γ) e.1 (γ.source.trans e.2.symm)).continuous

/-- The action of `π₁(ℂ ∖ {0}, 1)` on `𝔾_m ×_ℂ 𝔾_m`: move the factor of `X_i` to that of
`γ · X_i`, through the identifications of both with `𝔾_m`. -/
def cAction : FundamentalGroup CBase cBasePt →* Aut (∏ᶜ cFactor) :=
  (transportAut cFactorIso).comp cPerm

/-- A homotopy `p ≃ p ∘ h` makes `p_* ∘ δ_* ∘ h_*` the conjugate of `p_*` by the path
`t ↦ F(t, x)` followed by `p ∘ δ`. -/
theorem map_conj_of_homotopy {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z]
    {p : C(Y, Z)} {h : C(Y, Y)} (F : p.Homotopy (p.comp h)) {x y : Y} (δ : Path (h x) y)
    (a : FundamentalGroup Y x) :
    FundamentalGroup.map p y
        (FundamentalGroup.fundamentalGroupMulEquivOfPath δ (FundamentalGroup.map h x a)) =
      ((Groupoid.isoEquivHom _ _).symm ((FundamentalGroupoidFunctor.homotopicMapsNatIso F).app
          (FundamentalGroupoid.mk x)) ≪≫
        (FundamentalGroupoid.map p).mapIso
          ((Groupoid.isoEquivHom _ _).symm (Path.Homotopic.Quotient.mk δ))).conj
        (FundamentalGroup.map p x a) := by
  erw [Iso.trans_conj]
  change (FundamentalGroupoid.map p).map (Iso.conj _ _) = _
  rw [Functor.map_conj]
  congr 1
  have hnat := (FundamentalGroupoidFunctor.homotopicMapsNatIso F).naturality a
  have hcomp : (FundamentalGroupoid.map (p.comp h)).map a =
      (FundamentalGroupoid.map p).map ((FundamentalGroupoid.map h).map a) := by
    induction a using Path.Homotopic.Quotient.ind with
    | mk a => rfl
  change _ = Groupoid.inv ((FundamentalGroupoidFunctor.homotopicMapsNatIso F).app _) ≫
    (FundamentalGroupoid.map p).map a ≫ (FundamentalGroupoidFunctor.homotopicMapsNatIso F).app _
  rw [hnat, ← Category.assoc, Groupoid.inv_comp, Category.id_comp, hcomp]
  rfl

/-- In `π₁(S¹, 1)^ab`, conjugation is trivial. -/
theorem abelianization_of_conj {Z : Type*} [TopologicalSpace Z] {z : Z}
    (β : FundamentalGroupoid.mk z ≅ FundamentalGroupoid.mk z) (b : FundamentalGroup Z z) :
    Abelianization.of (β.conj b) = Abelianization.of b := by
  let g : FundamentalGroup Z z := β.hom
  have hinv : β.inv = g⁻¹ :=
    @eq_inv_of_mul_eq_one_left (FundamentalGroup Z z) _ β.inv g β.hom_inv_id
  have : β.conj b = g * b * g⁻¹ := by
    rw [Iso.conj_apply, ← hinv]
    rfl
  rw [this, map_mul, map_mul, map_inv, mul_inv_cancel_comm]

/-- The `w`-coordinate of a lift `Φ`, a homotopy from `p` to `p ∘ h`. -/
def cHomotopy (Φ : C(unitInterval × CFib, CTotal)) (h : C(CFib, CFib))
    (h0 : ∀ z, Φ (0, z) = z.1) (h1 : ∀ z, (h z).1 = Φ (1, z)) :
    cProj.Homotopy (cProj.comp h) where
  toFun q := (Φ q).2
  continuous_toFun := continuous_snd.comp Φ.continuous
  map_zero_left z := congrArg Prod.snd (h0 z)
  map_one_left z := congrArg Prod.snd (h1 z).symm

/-- The identification `inv_{GL₁}(R_i) = ℂ[π₁(S¹)^ab] = inv_{GL₁}(R_j)`. -/
def cTheta (i j : ConnectedComponents CFib) :
    conjInvariants (cCorep i) →ₐ[kC] conjInvariants (cCorep j) :=
  ((cInvEquiv i).symm.trans (cInvEquiv j)).toAlgHom

theorem coe_cTheta (i j : ConnectedComponents CFib) (g : conjInvariants (cCorep i)) :
    (cTheta i j g : circleAlg) = g := by
  simp [cTheta, cInvEquiv]

/-- On each factor, the inverse action is `Spec` of the identity of `ℂ[π₁(S¹)^ab]`. -/
theorem cAction_inv_π (γ : FundamentalGroup CBase cBasePt) (i : ConnectedComponents CFib) :
    ((cAction γ).inv ≫ Pi.π cFactor i).left = (Pi.π cFactor (cPerm γ i)).left ≫
      Spec.map (CommRingCat.ofHom (cTheta i (cPerm γ i)).toRingHom) := by
  rw [cAction, MonoidHom.comp_apply, transportAut_inv_π, Over.comp_left, Over.comp_left]
  rw [cFactorIso, cFactorIso, overSpecIso_hom_left, overSpecIso_inv_left]
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
  rfl

/-- The transport `δ_* ∘ h_*` along any lift of a loop induces, on `Hom(π₁(X_i), GL₁)`, the
identification of both corepresentations with `ℂ[π₁(S¹)^ab]`. -/
theorem cCorep_transport (Φ : C(unitInterval × CFib, CTotal)) (h : C(CFib, CFib))
    (h0 : ∀ z, Φ (0, z) = z.1) (h1 : ∀ z, (h z).1 = Φ (1, z)) (i j : ConnectedComponents CFib)
    (δ : Path (h (cBase i)) (cBase j)) {A : CommAlgCat.{0} kC} (φ : circleAlg ⟶ A) :
    ((cCorep j).homEquiv φ).comp
        ((FundamentalGroup.fundamentalGroupMulEquivOfPath δ).toMonoidHom.comp
          (FundamentalGroup.map h (cBase i))) = (cCorep i).homEquiv φ := by
  refine MonoidHom.ext fun a => ?_
  have hab : Abelianization.of (cPi1 j (FundamentalGroup.fundamentalGroupMulEquivOfPath δ
      (FundamentalGroup.map h (cBase i) a))) = Abelianization.of (cPi1 i a) :=
    (congrArg Abelianization.of (map_conj_of_homotopy (cHomotopy Φ h h0 h1) δ a)).trans
      (abelianization_of_conj _ _)
  exact congrArg (fun m => (glOne A).symm (((MonoidAlgebra.lift kC A _).symm φ.hom).toHomUnits m))
    hab

/-- A loop moves each component along the lift `Φ(t, z, w) = (γ̃_z(t), w)`: the field
`perm_isTransport` of `circleFamilyStalkGL`. -/
theorem cPerm_isTransport (γ : Path cBasePt cBasePt) :
    ∃ (Φ : C(unitInterval × CFib, CTotal)) (h : CFib → CFib),
      (∀ t z, circleFamily (Φ (t, z)) = γ t) ∧ (∀ z, Φ (0, z) = z.1) ∧
        (∀ z, (h z).1 = Φ (1, z)) ∧
        ∀ z, cPerm (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ))
          (ConnectedComponents.mk z) = ConnectedComponents.mk (h z) :=
  ⟨⟨fun p => (cLiftFam γ (p.1, cRoot p.2), p.2.1.2),
      ((continuous_cLiftFam γ).comp (continuous_fst.prodMk
        (continuous_cRoot.comp continuous_snd))).prodMk
        (continuous_snd.comp (continuous_cFib_val.comp continuous_snd))⟩,
    cFibAct (isCoveringMap_sq.monodromyPerm (⟨1, one_ne_zero⟩ : Punctured)
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ))),
    fun t _ => congrFun (isCoveringMap_sq.liftPath_lifts (cPathP γ) _ _) t,
    fun _ => Prod.ext (isCoveringMap_sq.liftPath_zero _ _ _) rfl,
    fun _ => rfl, fun _ => rfl⟩

/-- The action carries the factor of `X_i` to that of `γ · X_i`: the field `action_permutes`. -/
theorem cAction_permutes (γ : FundamentalGroup CBase cBasePt) (i : ConnectedComponents CFib) :
    ∃ e : cFactor i ≅ cFactor (cPerm γ i),
      (cAction γ).hom ≫ Pi.π cFactor (cPerm γ i) = Pi.π cFactor i ≫ e.hom :=
  ⟨cFactorIso i ≪≫ (cFactorIso (cPerm γ i)).symm, by
    rw [cAction, MonoidHom.comp_apply, transportAut_hom_π, Iso.trans_hom, Iso.symm_hom]⟩

/-- On each factor the action is precomposition with the transport on `π₁`: the field
`action_transport` of `circleFamilyStalkGL`. -/
theorem cAction_transport (γ : Path cBasePt cBasePt) (Φ : C(unitInterval × CFib, CTotal))
    (h : C(CFib, CFib)) (h0 : ∀ z, Φ (0, z) = z.1) (h1 : ∀ z, (h z).1 = Φ (1, z))
    (i : ConnectedComponents CFib)
    (δ : Path (h (cBase i)) (cBase (cPerm (FundamentalGroup.fromPath (.mk γ)) i))) :
    ∃ θ : conjInvariants (cCorep i) →ₐ[kC]
      conjInvariants (cCorep (cPerm (FundamentalGroup.fromPath (.mk γ)) i)),
      ((cAction (FundamentalGroup.fromPath (.mk γ))).inv ≫ Pi.π cFactor i).left =
        (Pi.π cFactor (cPerm (FundamentalGroup.fromPath (.mk γ)) i)).left ≫
          Spec.map (CommRingCat.ofHom θ.toRingHom) ∧
      ∀ (g : conjInvariants (cCorep i)) (A : CommAlgCat.{0} kC) (φ : circleAlg ⟶ A),
        φ (θ g : circleAlg) = (cCorep i).homEquiv.symm
          (((cCorep (cPerm (FundamentalGroup.fromPath (.mk γ)) i)).homEquiv φ).comp
            ((FundamentalGroup.fundamentalGroupMulEquivOfPath δ).toMonoidHom.comp
              (FundamentalGroup.map h (cBase i)))) g :=
  ⟨cTheta _ _, cAction_inv_π _ i, fun g A φ => by
    rw [cCorep_transport Φ h h0 h1 i _ δ φ, Equiv.symm_apply_apply, coe_cTheta]⟩

/-- The parent data of `circleFamilyStalkGL`: the permutation `cPerm` and the action `cAction`
on `𝔾_m ×_ℂ 𝔾_m`. (`action_permutes` is proved here in place: handing over the finished term
`cAction_permutes` makes the unifier unfold both sides and time out.) -/
def circleFamilyStalk : RelativeBettiModuliStalk circleFamily cBasePt cFactor := by
  refine ⟨cPerm, cPerm_isTransport, cAction, fun γ i => ?_⟩
  refine ⟨cFactorIso i ≪≫ (cFactorIso (cPerm γ i)).symm, ?_⟩
  rw [cAction, MonoidHom.comp_apply, transportAut_hom_π, Iso.trans_hom, Iso.symm_hom]

/-- **The stalk of `M_B(X/S, 1)` over `k = ℂ` at `s = 1` for `X = (ℂ ∖ {0}) × S¹ → S = ℂ ∖ {0}`,
`(z, w) ↦ z²`.** The fibre `{±1} × S¹` has the two components `{±1} × S¹`, with base points
`(±1, 1)`; each factor is `M_B(S¹, 1) = Spec ℂ[π₁(S¹)^ab] = 𝔾_m` (`cCorep`, every function on
`Hom(π₁, GL₁)` being invariant), and the stalk is `𝔾_m ×_ℂ 𝔾_m`. A loop permutes the components
by the monodromy of `z ↦ z²` (`cPerm`, lift `Φ(t, z, w) = (γ̃_z(t), w)`) and moves the factors
along (`cAction`). On each factor the action is precomposition with the transport `δ_* ∘ h_*`:
the `w`-coordinate of any lift is a homotopy `p ≃ p ∘ h`, so the transport is conjugation in
`π₁(S¹)`, trivial on `π₁(S¹)^ab` (`cAction_transport`). -/
def circleFamilyStalkGL :
    RelativeBettiModuliStalkGL circleFamily cBasePt 1 cBase cBase_spec cCorep := by
  refine { toRelativeBettiModuliStalk := circleFamilyStalk, action_transport := ?_ }
  intro γ Φ h _ h0 h1 i δ
  exact cAction_transport γ Φ h h0 h1 i δ

/-- The loop `t ↦ e^{2πit}` around `0` at `s = 1` in `CBase`. -/
def cAroundZero : Path cBasePt cBasePt where
  toFun t := (⟨Complex.exp (2 * Real.pi * Complex.I * (t : ℝ)), Complex.exp_ne_zero _⟩ :
    Punctured)
  continuous_toFun := Continuous.subtype_mk (by fun_prop) _
  source' := Subtype.ext (by simp [cBasePt])
  target' := Subtype.ext (by simp [cBasePt])

/-- The half loop `t ↦ e^{πit}` is the lift of `cAroundZero` from `1`. -/
theorem cHalfAround_eq_liftPath (e : Roots) (he : e.1 = ⟨1, one_ne_zero⟩) :
    halfAround = isCoveringMap_sq.liftPath (cPathP cAroundZero) e.1
      (cAroundZero.source.trans e.2.symm) := by
  refine (isCoveringMap_sq.eq_liftPath_iff _).2 ⟨?_, funext fun t => ?_, ?_⟩
  · exact Continuous.subtype_mk (by fun_prop) _
  · refine Subtype.ext ?_
    change Complex.exp (Real.pi * Complex.I * (t : ℝ)) ^ 2 =
      Complex.exp (2 * Real.pi * Complex.I * (t : ℝ))
    rw [← Complex.exp_nat_mul]
    ring_nf
  · rw [he]
    exact Subtype.ext (by simp [halfAround])

/-- The monodromy of `(z, w) ↦ z²` around `0` swaps the two circles `{1} × S¹` and `{-1} × S¹`
of the fibre: the permutation of `circleFamilyStalkGL` is not trivial. -/
theorem cPerm_aroundZero_ne_one :
    cPerm (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk cAroundZero)) ≠ 1 := by
  intro h
  let x : CFib := ⟨((⟨1, one_ne_zero⟩ : Punctured), 1), Subtype.ext (one_pow 2)⟩
  have hc := congrArg (fun σ => σ (ConnectedComponents.mk x)) h
  have hmem := ConnectedComponents.coe_eq_coe'.1 hc
  have hconst := isPreconnected_connectedComponent.constant continuous_cRoot.continuousOn hmem
    (mem_connectedComponent (x := x))
  have hv := congrArg (fun e => (e.1.1 : ℂ)) hconst
  change ((isCoveringMap_sq.liftPath (cPathP cAroundZero) (cRoot x).1
    (cAroundZero.source.trans (cRoot x).2.symm) 1 : Punctured) : ℂ) = 1 at hv
  rw [← cHalfAround_eq_liftPath (cRoot x) rfl] at hv
  simp [halfAround, Complex.exp_pi_mul_I] at hv
  norm_num at hv

end CircleFamily

end RT.Witnesses.RepresentationTheory.GeometricLanglands.NonabelianHodge.Betti
