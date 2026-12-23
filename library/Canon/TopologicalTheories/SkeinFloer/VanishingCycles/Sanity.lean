/-
Values of the twisted vanishing cycles in first examples.
-/
import Canon.TopologicalTheories.SkeinFloer.VanishingCycles
import Canon.Lemmas.MicrolocalSheaf.Derived.StalkGerm
import Canon.Lemmas.TopologicalTheories.SkeinFloer.Cochains.CochainFunctor
import Canon.Lemmas.TopologicalTheories.SkeinFloer.Quadratic.MappingConeHomology
import Canon.Lemmas.TopologicalTheories.SkeinFloer.Cochains.GlobalCocycles
import Canon.Lemmas.TopologicalTheories.SkeinFloer.Examples.IdentityPullback
import Canon.Lemmas.TopologicalTheories.SkeinFloer.Examples.QuadraticStalk
import Canon.Lemmas.TopologicalTheories.SkeinFloer.Examples.TwistedLine
import Canon.Lemmas.TopologicalTheories.SkeinFloer.Sheafified.PullbackStalk
import Canon.Lemmas.TopologicalTheories.SkeinFloer.Sheafified.Stalk
import Canon.Lemmas.SingularCohomology.Chains
import Canon.Lemmas.SingularCohomology.TotallyDisconnected
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.CategoryTheory.Preadditive.Biproducts

/-!
# Examples of twisted vanishing cycles

* `f = 0` gives the local system of the double cover, in degree `-n`
  (`twistedVanishingCycles_zero`, `finrank_homology_stalk_point`).
* At the origin of the plane `z ^ m` has `m - 1` classes, all in degree zero
  (`finrank_homology_stalk_power`): none at a smooth point, one at a Morse point.
* A sum of squares in `m` of `l + m` variables has one class, in degree `-l`, along their zero
  set (`finrank_stalk_clean`): a Morse point in every dimension and the clean critical sets.
* On the circle the double cover of the coordinate has no global cycle of degree zero and the
  trivial one has one (`twisted_circle_no_global_cycle`, `constant_circle_global_cycle`).
* The logarithms are those of the function, not of its twist (`range_logSqrtCover_hom`).
* Along the punctured critical line of `y ^ 2` the classes twisted by the coordinate of the line
  have no global section and the untwisted ones have one (`twisted_line_no_global_section`,
  `untwisted_line_global_section`).
* Pull-back along an identity fixes every germ (`twistedVanishingCyclesPullback_identity`).
* Pull-back along the identity of a point fixes the germs of degree zero, which are not all zero
  (`twistedVanishingCyclesPullback_point_self`).
-/

noncomputable section

namespace FarTopology.SkeinFloer.VanishingCyclesTest

open CategoryTheory Limits TopologicalSpace Opposite TopCat.Sheaf.Microlocal AlgebraicTopology

attribute [local instance] MicrolocalSheaf.pullback_preservesFiniteLimits
  MicrolocalSheaf.pullback_additive

variable (k : Type) [Field k] {U P : TopCat.{0}}

/-- The zero function has no logarithm anywhere. -/
theorem isEmpty_logSqrtCover_zero (φ : U → ℂ) : IsEmpty (logSqrtCover (fun _ => 0) φ).left :=
  ⟨fun p => Complex.exp_ne_zero _ p.2.2⟩

/-- The logarithms are those of `f` alone, whatever the twist: the pulled back cover lies over
exactly the points where `f` has no zero, also at the zeros of `φ`. -/
theorem range_logSqrtCover_hom (f φ : U → ℂ) :
    Set.range (logSqrtCover f φ).hom = {u | f u ≠ 0} :=
  Set.ext fun u => ⟨fun ⟨p, hp⟩ h0 => Complex.exp_ne_zero _
      ((p.2.2.trans (congrArg f hp)).trans h0),
    fun hu => (IsAlgClosed.exists_pow_nat_eq (φ u) two_pos).elim fun s hs =>
      ⟨⟨(u, s, Complex.log (f u)), hs, Complex.exp_log hu⟩, rfl⟩⟩

/-- The twisted nearby cycles of the zero function vanish. -/
theorem isZero_oddPart_logSqrtCover_zero (φ : U → ℂ) (i : P ⟶ U) :
    IsZero (oddPart (restrictedCochains k i) (logSqrtCover (fun _ => 0) φ)
      (logSqrtDeck (fun _ => 0) φ)) := by
  have := isEmpty_logSqrtCover_zero φ
  exact IsZero.of_mono (kernel.ι _) (isZero_cochainSheaf_pullback_of_isEmpty k i _)

/-- **A zero function gives the shifted local system**: the twisted vanishing cycles of `f = 0`
are the odd cochains of the double cover, moved to degree `-n`. -/
theorem twistedVanishingCycles_zero (φ : U → ℂ) (i : P ⟶ U) (n : ℤ) :
    Nonempty (twistedVanishingCycles k (fun _ => 0) φ i n ≅
      (oddPart (restrictedCochains k i) (sqrtCover φ) (sqrtDeck φ))⟦n⟧) := by
  obtain ⟨e⟩ := nonempty_mappingCone_iso_of_isZero
    (twistedNearbyComparison k (fun _ => 0) φ i) (isZero_oddPart_logSqrtCover_zero k φ i)
  exact ⟨(shiftFunctor _ (n - 1)).mapIso e ≪≫
    ((shiftFunctorAdd' _ (1 : ℤ) (n - 1) n (by omega)).app _).symm⟩

section Stalk

variable (i : P ⟶ U) (x : P)

/-- The stalk of the inverse image of a sheafification is that of the presheaf. -/
def sheafifyStalkIso :
    (sheafify k U ⋙ TopCat.Sheaf.pullback (ModuleCat.{0} k) i) ⋙ moduleStalk k x ≅
      TopCat.Presheaf.stalkFunctor (ModuleCat.{0} k) (i x) :=
  Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft (sheafify k U) (pullbackStalkIso i x) ≪≫
    (NatIso.ofComponents (F := TopCat.Presheaf.stalkFunctor (ModuleCat.{0} k) (i x))
      (G := sheafify k U ⋙ moduleStalk k (i x))
      (fun F => @asIso _ _ _ _ ((TopCat.Presheaf.stalkFunctor (ModuleCat.{0} k) (i x)).map
          (toSheafify (Opens.grothendieckTopology U) F))
        (TopCat.Presheaf.stalkFunctor_map_unit_toSheafify_isIso (i x) _ F))
      (fun {F G} η => by
        exact ((TopCat.Presheaf.stalkFunctor (ModuleCat.{0} k) (i x)).map_comp _ _).symm.trans
          ((congrArg _ (toSheafify_naturality (Opens.grothendieckTopology U) η)).trans
            ((TopCat.Presheaf.stalkFunctor (ModuleCat.{0} k) (i x)).map_comp _ _)))).symm

/-- Taking stalks is additive. -/
theorem moduleStalk_additive : (moduleStalk k x).Additive :=
  Functor.additive_of_preserves_binary_products _

attribute [local instance] moduleStalk_additive

/-- The stalk at `x` of a complex of sheaves. -/
abbrev stalkComplex : CochainComplex (P.Sheaf (ModuleCat.{0} k)) ℤ ⥤
    CochainComplex (ModuleCat.{0} k) ℤ :=
  (moduleStalk k x).mapHomologicalComplex _

/-- The germs at `u` of the cochains of the inverse images of open sets. -/
def fibreGerms (u : U) : (Over U)ᵒᵖ ⥤ CochainComplex (ModuleCat.{0} k) ℤ :=
  cochainPresheaf k U ⋙
    (TopCat.Presheaf.stalkFunctor (ModuleCat.{0} k) u).mapHomologicalComplex _

/-- The stalk of the restricted cochains is the germ of the cochains. -/
def stalkCochainsIso :
    restrictedCochains k i ⋙ stalkComplex k x ≅ fibreGerms k (i x) :=
  Functor.isoWhiskerLeft (cochainPresheaf k U)
    (NatIso.mapHomologicalComplex (sheafifyStalkIso k i x) (ComplexShape.up ℤ))

/-- The stalk of the odd cochains is the odd part of the germs. -/
def stalkOddIso (q : Over U) (τ : q ⟶ q) :
    (stalkComplex k x).obj (oddPart (restrictedCochains k i) q τ) ≅
      oddPart (fibreGerms k (i x)) q τ :=
  haveI : PreservesLimit (parallelPair
      (𝟙 ((restrictedCochains k i).obj (op q)) + (restrictedCochains k i).map τ.op) 0)
      (stalkComplex k x) := inferInstance
  PreservesKernel.iso (stalkComplex k x) _ ≪≫
    kernel.mapIso _ _ ((stalkCochainsIso k i x).app (op q)) ((stalkCochainsIso k i x).app (op q))
      (by
        have n := (stalkCochainsIso k i x).hom.naturality τ.op
        simp only [Functor.comp_map] at n
        rw [Functor.map_add, CategoryTheory.Functor.map_id, Preadditive.add_comp,
          Preadditive.comp_add, Category.id_comp, Category.comp_id]
        exact congrArg (_ + ·) n)

/-- The stalk identification of odd parts is that of cochains on the underlying classes. -/
theorem stalkOddIso_hom_ι (q : Over U) (τ : q ⟶ q) :
    (stalkOddIso k i x q τ).hom ≫ kernel.ι _ =
      (stalkComplex k x).map (kernel.ι _) ≫ (stalkCochainsIso k i x).hom.app (op q) := by
  simp [stalkOddIso]

/-- The stalk identification of odd parts is natural in the space over the base. -/
theorem stalkOddIso_naturality {q q' : Over U} {τ : q ⟶ q} {τ' : q' ⟶ q'} (h : q' ⟶ q)
    (w : τ' ≫ h = h ≫ τ) :
    (stalkComplex k x).map (oddPartMap (restrictedCochains k i) h w) ≫
        (stalkOddIso k i x q' τ').hom =
      (stalkOddIso k i x q τ).hom ≫ oddPartMap (fibreGerms k (i x)) h w := by
  have n := (stalkCochainsIso k i x).hom.naturality h.op
  simp only [Functor.comp_map] at n
  rw [← cancel_mono (kernel.ι _), Category.assoc, Category.assoc, stalkOddIso_hom_ι]
  simp only [oddPartMap, kernel.map, kernel.lift_ι]
  rw [reassoc_of% stalkOddIso_hom_ι, ← n]
  simp only [← Category.assoc, ← Functor.map_comp, kernel.lift_ι]

end Stalk

section Model

/-- A map inducing isomorphisms in singular cohomology gives a quasi-isomorphism of cochains. -/
theorem quasiIso_cochainFunctor_map {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (g : C(X, Y))
    (h : ∀ m, Function.Bijective (singularCohomologyB.map k k m g)) :
    QuasiIso ((cochainFunctor k).map (TopCat.ofHom g).op) := by
  refine ⟨fun j => ?_⟩
  rw [quasiIsoAt_iff_isIso_homologyMap, ConcreteCategory.isIso_iff_bijective]
  rcases lt_or_ge j 0 with hj | hj
  · have := ModuleCat.subsingleton_of_isZero (HomologicalComplex.ExactAt.isZero_homology
      (ShortComplex.exact_of_isZero_X₂ _ (isZero_cochainFunctor_X k X hj)) :
        IsZero (((cochainFunctor k).obj (op (TopCat.of X))).homology j))
    have := ModuleCat.subsingleton_of_isZero (HomologicalComplex.ExactAt.isZero_homology
      (ShortComplex.exact_of_isZero_X₂ _ (isZero_cochainFunctor_X k Y hj)) :
        IsZero (((cochainFunctor k).obj (op (TopCat.of Y))).homology j))
    exact ⟨fun a b _ => Subsingleton.elim a b, fun b => ⟨0, Subsingleton.elim _ b⟩⟩
  · obtain ⟨m, rfl⟩ : ∃ m : ℕ, j = m := ⟨j.toNat, by omega⟩
    constructor
    · intro a b hab
      obtain ⟨a, rfl⟩ := (cochainHomologyEquiv k Y m).surjective a
      obtain ⟨b, rfl⟩ := (cochainHomologyEquiv k Y m).surjective b
      erw [cochainHomologyEquiv_map, cochainHomologyEquiv_map] at hab
      rw [(h m).1 ((cochainHomologyEquiv k X m).injective hab)]
    · intro c
      obtain ⟨c, rfl⟩ := (cochainHomologyEquiv k X m).surjective c
      obtain ⟨b, rfl⟩ := (h m).2 c
      exact ⟨cochainHomologyEquiv k Y m b, cochainHomologyEquiv_map k g m b⟩

variable (u : U)

/-- Taking the germ of a cochain of the whole space. -/
def germTop (q : Over U) :
    (cochainFunctor k).obj (op (((preimageSpaces U).obj q).obj ⊤)) ⟶ (fibreGerms k u).obj (op q) where
  f j := (((cochainPresheaf k U).obj (op q)).X j).germ ⊤ u (Opens.mem_top u)
  comm' j l _ :=
    (TopCat.Presheaf.stalkFunctor_map_germ ⊤ u (Opens.mem_top u)
      (((cochainPresheaf k U).obj (op q)).d j l))

variable {q q' : Over U} {D D' : TopCat.{0}}

/-- A projection to a model space over every open set. -/
def projOn (π : q.left ⟶ D) (V : Opens U) : ((preimageSpaces U).obj q).obj V ⟶ D :=
  TopCat.ofHom ⟨fun z => π z.1, π.hom.continuous.comp continuous_subtype_val⟩

/-- Germs of the cochains pulled back from a model space. -/
def fibreModel (π : q.left ⟶ D) :
    (cochainFunctor k).obj (op D) ⟶ (fibreGerms k u).obj (op q) :=
  (cochainFunctor k).map (projOn π ⊤).op ≫ germTop k u q

/-- Pull-back from models commutes with maps of spaces and models. -/
theorem fibreModel_naturality (π : q.left ⟶ D) (π' : q'.left ⟶ D') (g : q' ⟶ q) (h : D' ⟶ D)
    (w : g.left ≫ π = π' ≫ h) :
    fibreModel k u π ≫ (fibreGerms k u).map g.op =
      (cochainFunctor k).map h.op ≫ fibreModel k u π' := by
  have hg : germTop k u q ≫ (fibreGerms k u).map g.op =
      (cochainFunctor k).map (((preimageSpaces U).map g).app ⊤).op ≫ germTop k u q' := by
    ext j : 1
    exact TopCat.Presheaf.stalkFunctor_map_germ ⊤ u (Opens.mem_top u)
      (((cochainPresheaf k U).map g.op).f j)
  have hp : ((preimageSpaces U).map g).app ⊤ ≫ projOn π ⊤ = projOn π' ⊤ ≫ h := by
    ext z
    exact ConcreteCategory.congr_hom w z.1
  rw [fibreModel, fibreModel, Category.assoc, hg, ← Functor.map_comp_assoc,
    ← Functor.map_comp_assoc, ← op_comp, ← op_comp, hp]

/-- The germ of a pulled back cochain may be taken on any neighbourhood. -/
theorem germ_projOn (π : q.left ⟶ D) {V : Opens U} (hu : u ∈ V) (j : ℤ)
    (z : ((cochainFunctor k).obj (op D)).X j) :
    (fibreModel k u π).f j z =
      (((cochainPresheaf k U).obj (op q)).X j).germ V u hu
        (((cochainFunctor k).map (projOn π V).op).f j z) := by
  refine ((((cochainPresheaf k U).obj (op q)).X j).germ_res_apply
    (homOfLE (le_top : V ≤ ⊤)) u hu _).symm.trans (congrArg _ ?_)
  have : ((preimageSpaces U).obj q).map (homOfLE (le_top : V ≤ ⊤)) ≫ projOn π ⊤ = projOn π V := rfl
  rw [← this, op_comp, (cochainFunctor k).map_comp]
  rfl

/-- The model computes the germs when small inverse images have the cohomology of the model. -/
theorem quasiIso_fibreModel (π : q.left ⟶ D)
    (h : ∀ W : Opens U, u ∈ W → ∃ V ≤ W, u ∈ V ∧
      ∀ m, Function.Bijective (singularCohomologyB.map k k m (projOn π V).hom)) :
    QuasiIso (fibreModel k u π) := by
  refine ⟨fun j => ?_⟩
  rw [quasiIsoAt_iff' _ (j - 1) j (j + 1) (by simp) (by simp),
    ShortComplex.quasiIso_iff_forall_cycle]
  let Q := (cochainPresheaf k U).obj (op q)
  have hq : ∀ V : Opens U,
      (∀ m, Function.Bijective (singularCohomologyB.map k k m (projOn π V).hom)) →
      _ := fun V hV => (ShortComplex.quasiIso_iff_forall_cycle
        ((HomologicalComplex.shortComplexFunctor' (ModuleCat.{0} k) (ComplexShape.up ℤ)
          (j - 1) j (j + 1)).map ((cochainFunctor k).map (projOn π V).op))).1
        ((quasiIsoAt_iff' _ (j - 1) j (j + 1) (by simp) (by simp)).1
          ((quasiIso_cochainFunctor_map k (projOn π V).hom hV).quasiIsoAt j))
  have hd : ∀ (a b : ℤ) {V : Opens U} (hu : u ∈ V) (c : (Q.X a).obj (op V)),
      ((fibreGerms k u).obj (op q)).d a b ((Q.X a).germ V u hu c) =
        (Q.X b).germ V u hu ((Q.d a b).app (op V) c) := fun a b V hu c =>
    TopCat.Presheaf.stalkFunctor_map_germ_apply V u hu (Q.d a b) c
  constructor
  · intro w hw
    obtain ⟨W, hW, c, rfl⟩ := (Q.X j).exists_germ_eq w
    have hc := (hd j (j + 1) hW c).symm.trans (hw.trans (map_zero ((Q.X (j+1)).germ W u hW).hom).symm)
    obtain ⟨W', hW', i₁, i₂, he⟩ := (Q.X (j+1)).germ_eq u hW hW _ _ hc
    obtain ⟨V, hV, huV, hb⟩ := h W' hW'
    obtain ⟨z, y, hz, hy⟩ := (hq V hb).1 ((Q.X j).map (homOfLE (hV.trans i₁.le)).op c) (by
      refine (ConcreteCategory.congr_hom ((Q.d j (j + 1)).naturality
        (homOfLE (hV.trans i₁.le)).op) c).trans ?_
      have e := congrArg (fun x => (Q.X (j+1)).map (homOfLE hV).op x) he
      simp only [map_zero] at e
      refine Eq.trans ?_ e
      exact ConcreteCategory.congr_hom ((Q.X (j+1)).map_comp i₁.op (homOfLE hV).op) _)
    refine ⟨z, (Q.X (j-1)).germ V u huV y, hz, ?_⟩
    refine (hd (j-1) j huV y).trans ((congrArg ((Q.X j).germ V u huV) hy).trans ?_)
    refine (map_sub _ _ _).trans ?_
    exact congrArg₂ (· - ·) (germ_projOn k u π huV j z).symm
      ((Q.X j).germ_res_apply (homOfLE (hV.trans i₁.le)) u huV c)
  · intro z y hz hy
    obtain ⟨W, hW, b, rfl⟩ := (Q.X (j-1)).exists_germ_eq y
    have hb' := (hd (j-1) j hW b).symm.trans (hy.trans (germ_projOn k u π hW j z))
    obtain ⟨W', hW', i₁, i₂, he⟩ := (Q.X j).germ_eq u hW hW _ _ hb'
    obtain ⟨V, hV, huV, hb⟩ := h W' hW'
    refine (hq V hb).2 z ((Q.X (j-1)).map (homOfLE (hV.trans i₁.le)).op b) hz ?_
    refine (ConcreteCategory.congr_hom ((Q.d (j - 1) j).naturality
        (homOfLE (hV.trans i₁.le)).op) b).trans ?_
    have e := congrArg (fun x => (Q.X j).map (homOfLE hV).op x) he
    refine ((ConcreteCategory.congr_hom ((Q.X j).map_comp i₁.op (homOfLE hV).op) _).trans e).trans ?_
    refine (ConcreteCategory.congr_hom ((Q.X j).map_comp i₂.op (homOfLE hV).op) _).symm.trans ?_
    have : ((preimageSpaces U).obj q).map (homOfLE (hV.trans i₁.le)) ≫ projOn π W = projOn π V :=
      rfl
    change _ = ((cochainFunctor k).map (projOn π V).op).f j z
    rw [← this, op_comp, (cochainFunctor k).map_comp]
    rfl

end Model

section OddHomology

open HomologicalComplex (homologyMap)

/-- Where two is invertible, the classes of the odd part inject and are the odd classes. -/
theorem homologyMap_oddι (h2 : (2 : k) ≠ 0) {K : CochainComplex (ModuleCat.{0} k) ℤ} (τ : K ⟶ K)
    (hτ : τ ≫ τ = 𝟙 K) (j : ℤ) :
    Function.Injective (homologyMap (kernel.ι (𝟙 K + τ)) j) ∧
      ∀ c, c ∈ Set.range (homologyMap (kernel.ι (𝟙 K + τ)) j) ↔ homologyMap τ j c = -c := by
  let r : K ⟶ kernel (𝟙 K + τ) := kernel.lift _ (𝟙 K - τ) (by
    rw [Preadditive.sub_comp, Preadditive.comp_add, Preadditive.comp_add, hτ]
    simp only [Category.id_comp, Category.comp_id]
    abel)
  have hι : kernel.ι (𝟙 K + τ) ≫ τ = -kernel.ι (𝟙 K + τ) :=
    eq_neg_of_add_eq_zero_right (by
      have := kernel.condition (𝟙 K + τ)
      rwa [Preadditive.comp_add, Category.comp_id] at this)
  have hr : kernel.ι (𝟙 K + τ) ≫ r = 𝟙 _ + 𝟙 _ := by
    rw [← cancel_mono (kernel.ι (𝟙 K + τ)), Category.assoc, kernel.lift_ι, Preadditive.comp_sub,
      hι, Preadditive.add_comp, Category.id_comp, Category.comp_id, sub_neg_eq_add]
  have inj : ∀ c, homologyMap r j (homologyMap (kernel.ι (𝟙 K + τ)) j c) = c + c := fun c => by
    refine ((ConcreteCategory.congr_hom (HomologicalComplex.homologyMap_comp _ r j) c).symm.trans ?_)
    rw [hr, HomologicalComplex.homologyMap_add, HomologicalComplex.homologyMap_id]
    rfl
  refine ⟨fun a b hab => ?_, fun c => ⟨?_, fun hc => ?_⟩⟩
  · have := congrArg (homologyMap r j) hab
    rw [inj, inj, ← two_smul k a, ← two_smul k b] at this
    exact (smul_right_injective _ h2) this
  · rintro ⟨a, rfl⟩
    refine (ConcreteCategory.congr_hom (HomologicalComplex.homologyMap_comp _ τ j) a).symm.trans ?_
    rw [hι, HomologicalComplex.homologyMap_neg]
    rfl
  · refine ⟨homologyMap r j ((2 : k)⁻¹ • c), ?_⟩
    refine (ConcreteCategory.congr_hom (HomologicalComplex.homologyMap_comp r _ j) _).symm.trans ?_
    rw [kernel.lift_ι, HomologicalComplex.homologyMap_sub, HomologicalComplex.homologyMap_id]
    show (2 : k)⁻¹ • c - (homologyMap τ j).hom ((2 : k)⁻¹ • c) = c
    rw [map_smul]
    erw [hc]
    rw [smul_neg, sub_neg_eq_add, ← two_smul k ((2 : k)⁻¹ • c), smul_inv_smul₀ h2]

variable {k} in
/-- An equivariant quasi-isomorphism induces a bijection of the odd classes. -/
theorem bijective_homologyMap_oddMap (h2 : (2 : k) ≠ 0) {K L : CochainComplex (ModuleCat.{0} k) ℤ}
    {τ : K ⟶ K} {σ : L ⟶ L} (hτ : τ ≫ τ = 𝟙 K) (hσ : σ ≫ σ = 𝟙 L) (α : K ⟶ L) [QuasiIso α]
    (β : kernel (𝟙 K + τ) ⟶ kernel (𝟙 L + σ)) (w : τ ≫ α = α ≫ σ)
    (hβ : β ≫ kernel.ι _ = kernel.ι _ ≫ α) (j : ℤ) :
    Function.Bijective (homologyMap β j) := by
  have hα : Function.Bijective (homologyMap α j) :=
    (ConcreteCategory.isIso_iff_bijective _).1 inferInstance
  have sq : ∀ a, homologyMap (kernel.ι (𝟙 L + σ)) j (homologyMap β j a) =
      homologyMap α j (homologyMap (kernel.ι (𝟙 K + τ)) j a) := fun a => by
    refine (ConcreteCategory.congr_hom (HomologicalComplex.homologyMap_comp _ _ j) a).symm.trans ?_
    rw [hβ, HomologicalComplex.homologyMap_comp]
    rfl
  refine ⟨fun _ _ hab => (homologyMap_oddι k h2 τ hτ j).1 (hα.1 ?_), fun b => ?_⟩
  · rw [← sq, ← sq, hab]
  · obtain ⟨c, hc⟩ := hα.2 (homologyMap (kernel.ι (𝟙 L + σ)) j b)
    have hb := ((homologyMap_oddι k h2 σ hσ j).2 _).1 ⟨b, rfl⟩
    obtain ⟨a, ha⟩ := ((homologyMap_oddι k h2 τ hτ j).2 c).2 (hα.1 (by
      rw [map_neg, hc]
      refine Eq.trans ?_ hb
      refine (ConcreteCategory.congr_hom (HomologicalComplex.homologyMap_comp τ α j) c).symm.trans ?_
      rw [w, HomologicalComplex.homologyMap_comp]
      exact congrArg (homologyMap σ j) hc))
    exact ⟨a, (homologyMap_oddι k h2 σ hσ j).1 (by rw [sq, ha, hc])⟩

variable (D : TopCat.{0}) (σ : D ⟶ D)

/-- The functions negated by the involution. -/
def oddFunctions : Submodule k (D → k) where
  carrier := {φ | ∀ d, φ (σ d) = -φ d}
  add_mem' ha hb d := by simp [ha d, hb d, add_comm]
  zero_mem' d := by simp
  smul_mem' r φ h d := by simp [h d]

/-- A totally disconnected space has cohomology in degree zero alone. -/
theorem eq_zero_homology_cochains [TotallyDisconnectedSpace D] {j : ℤ} (hj : j ≠ 0)
    (c : ((cochainFunctor k).obj (op D)).homology j) : c = 0 := by
  rcases lt_or_ge j 0 with h | h
  · have := ModuleCat.subsingleton_of_isZero (HomologicalComplex.ExactAt.isZero_homology
      (ShortComplex.exact_of_isZero_X₂ _ (isZero_cochainFunctor_X k D h)) :
        IsZero (((cochainFunctor k).obj (op D)).homology j))
    exact Subsingleton.elim _ _
  · obtain ⟨m, rfl⟩ : ∃ m : ℕ, j = m := ⟨j.toNat, by omega⟩
    have := subsingleton_singularCohomology_of_totallyDisconnectedSpace k D k
      (n := m) (by omega)
    obtain ⟨a, rfl⟩ := (cochainHomologyEquiv k D m).surjective c
    rw [Subsingleton.elim a 0, map_zero]

/-- The classes of degree zero of a totally disconnected space are its functions. -/
def zeroClassEquiv [TotallyDisconnectedSpace D] :
    ↥(((cochainFunctor k).obj (op D)).homology 0) ≃ₗ[k] (D → k) :=
  (cochainHomologyEquiv k D 0).symm.trans
    (singularCohomologyZeroEquivFun k D k eq_of_joined_of_totallyDisconnectedSpace)

/-- Pull-back of classes of degree zero is composition of functions. -/
theorem zeroClassEquiv_map [TotallyDisconnectedSpace D] {D' : TopCat.{0}}
    [TotallyDisconnectedSpace D'] (p : D' ⟶ D)
    (c : ((cochainFunctor k).obj (op D)).homology 0) (d : D') :
    zeroClassEquiv k D' (homologyMap ((cochainFunctor k).map p.op) 0 c) d =
      zeroClassEquiv k D c (p d) := by
  obtain ⟨a, rfl⟩ := (cochainHomologyEquiv k D 0).surjective c
  have h : homologyMap ((cochainFunctor k).map p.op) 0 (cochainHomologyEquiv k D 0 a) =
      cochainHomologyEquiv k D' 0 (singularCohomologyB.map k k 0 p.hom a) :=
    cochainHomologyEquiv_map k p.hom 0 a
  rw [h]
  simp only [zeroClassEquiv, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]
  obtain ⟨φ, rfl⟩ := singularCohomologyB.exists_mk_eq a
  rw [singularCohomologyB.map_mk]
  refine (singularCohomologyZeroEquivFun_mk _ _ _).trans ?_
  refine Eq.trans ?_ (singularCohomologyZeroEquivFun_mk _ _ _).symm
  rfl

/-- An involution of a space is one on its cochains. -/
theorem involutive_map (hσ : σ ≫ σ = 𝟙 D) :
    (cochainFunctor k).map σ.op ≫ (cochainFunctor k).map σ.op =
      𝟙 ((cochainFunctor k).obj (op D)) := by
  rw [← Functor.map_comp, ← op_comp, hσ, op_id, CategoryTheory.Functor.map_id]

/-- The function of an odd class of degree zero. -/
def oddClassFun [TotallyDisconnectedSpace D] :
    ↥((oddPart (cochainFunctor k) D σ).homology 0) →ₗ[k] (D → k) :=
  (zeroClassEquiv k D).toLinearMap ∘ₗ (HomologicalComplex.homologyMap
    (kernel.ι (𝟙 ((cochainFunctor k).obj (op D)) + (cochainFunctor k).map σ.op)) 0).hom

/-- The function of an odd class is that of the class underneath. -/
theorem oddClassFun_apply [TotallyDisconnectedSpace D]
    (c : (oddPart (cochainFunctor k) D σ).homology 0) :
    oddClassFun k D σ c = zeroClassEquiv k D (homologyMap
      (kernel.ι (𝟙 ((cochainFunctor k).obj (op D)) + (cochainFunctor k).map σ.op)) 0 c) :=
  rfl

/-- The function of an odd class is odd. -/
theorem oddClassFun_mem [TotallyDisconnectedSpace D] (h2 : (2 : k) ≠ 0) (hσ : σ ≫ σ = 𝟙 D)
    (c : (oddPart (cochainFunctor k) D σ).homology 0) :
    oddClassFun k D σ c ∈ oddFunctions k D σ := fun d => by
  have h := ((homologyMap_oddι k h2 _ (involutive_map k D σ hσ) 0).2 _).1 ⟨c, rfl⟩
  rw [oddClassFun_apply, ← zeroClassEquiv_map k D σ, h, map_neg]
  rfl

/-- The odd classes of degree zero are the odd functions. -/
def oddClassEquiv [TotallyDisconnectedSpace D] (h2 : (2 : k) ≠ 0) (hσ : σ ≫ σ = 𝟙 D) :
    ↥((oddPart (cochainFunctor k) D σ).homology 0) ≃ₗ[k] oddFunctions k D σ :=
  LinearEquiv.ofBijective
    ((oddClassFun k D σ).codRestrict (oddFunctions k D σ) (oddClassFun_mem k D σ h2 hσ))
    (by
      constructor
      · intro a b hab
        have h := congrArg Subtype.val hab
        simp only [LinearMap.codRestrict_apply, oddClassFun_apply] at h
        exact (homologyMap_oddι k h2 _ (involutive_map k D σ hσ) 0).1
          ((zeroClassEquiv k D).injective h)
      · intro φ
        obtain ⟨a, ha⟩ := ((homologyMap_oddι k h2 _ (involutive_map k D σ hσ) 0).2
          ((zeroClassEquiv k D).symm φ.1)).2 (by
          apply (zeroClassEquiv k D).injective
          funext d
          rw [zeroClassEquiv_map, map_neg, Pi.neg_apply, LinearEquiv.apply_symm_apply]
          exact φ.2 d)
        refine ⟨a, Subtype.ext ?_⟩
        rw [LinearMap.codRestrict_apply, oddClassFun_apply, ha, LinearEquiv.apply_symm_apply])

/-- A totally disconnected model has odd classes in degree zero alone. -/
theorem eq_zero_homology_oddModel [TotallyDisconnectedSpace D] (h2 : (2 : k) ≠ 0)
    (hσ : σ ≫ σ = 𝟙 D) {j : ℤ} (hj : j ≠ 0) (c : (oddPart (cochainFunctor k) D σ).homology j) :
    c = 0 :=
  (homologyMap_oddι k h2 _ (involutive_map k D σ hσ) j).1
    ((eq_zero_homology_cochains k D hj _).trans (map_zero _).symm)

/-- A surjection of models is injective on odd classes. -/
theorem injective_homologyMap_oddModel [TotallyDisconnectedSpace D] {D' : TopCat.{0}}
    [TotallyDisconnectedSpace D'] {σ' : D' ⟶ D'} (p : D' ⟶ D) (w : σ' ≫ p = p ≫ σ)
    (hp : Function.Surjective p) (h2 : (2 : k) ≠ 0) (hσ : σ ≫ σ = 𝟙 D) (j : ℤ) :
    Function.Injective (homologyMap (oddPartMap (cochainFunctor k) p w) j) := by
  intro a b hab
  by_cases hj : j = 0
  · subst hj
    refine (homologyMap_oddι k h2 _ (involutive_map k D σ hσ) 0).1 ((zeroClassEquiv k D).injective ?_)
    funext d
    obtain ⟨d', rfl⟩ := hp d
    have h : ∀ c, homologyMap ((cochainFunctor k).map p.op) 0 (homologyMap
        (kernel.ι (𝟙 ((cochainFunctor k).obj (op D)) + (cochainFunctor k).map σ.op)) 0 c) =
        homologyMap (kernel.ι (𝟙 ((cochainFunctor k).obj (op D')) + (cochainFunctor k).map σ'.op)) 0
          (homologyMap (oddPartMap (cochainFunctor k) p w) 0 c) := fun c => by
      refine (ConcreteCategory.congr_hom (HomologicalComplex.homologyMap_comp _ _ 0) c).symm.trans ?_
      refine Eq.trans ?_
        (ConcreteCategory.congr_hom (HomologicalComplex.homologyMap_comp _ _ 0) c)
      rw [oddPartMap, kernel.lift_ι]
    rw [← zeroClassEquiv_map k D p, ← zeroClassEquiv_map k D p, h, h, hab]
  · rw [eq_zero_homology_oddModel k D σ h2 hσ hj a, eq_zero_homology_oddModel k D σ h2 hσ hj b]

end OddHomology

section OddModel

variable (u : U) {q q' : Over U} {τ : q ⟶ q} {τ' : q' ⟶ q'} {D D' : TopCat.{0}}
  {σ : D ⟶ D} {σ' : D' ⟶ D'}

/-- The odd cochains of a model go to the odd germs. -/
def oddModelMap (π : q.left ⟶ D) (w : τ.left ≫ π = π ≫ σ) :
    oddPart (cochainFunctor k) D σ ⟶ oddPart (fibreGerms k u) q τ :=
  kernel.map _ _ (fibreModel k u π) (fibreModel k u π) (by
    rw [Preadditive.add_comp, Preadditive.comp_add, Category.id_comp, Category.comp_id,
      fibreModel_naturality k u π π τ σ w])

/-- The comparison of odd models with odd germs is natural. -/
theorem oddModelMap_naturality (π : q.left ⟶ D) (w : τ.left ≫ π = π ≫ σ) (π' : q'.left ⟶ D')
    (w' : τ'.left ≫ π' = π' ≫ σ') (g : q' ⟶ q) (wg : τ' ≫ g = g ≫ τ) (h : D' ⟶ D)
    (wh : σ' ≫ h = h ≫ σ) (e : g.left ≫ π = π' ≫ h) :
    oddModelMap k u π w ≫ oddPartMap (fibreGerms k u) g wg =
      oddPartMap (cochainFunctor k) h wh ≫ oddModelMap k u π' w' := by
  rw [← cancel_mono (kernel.ι _)]
  simp only [oddModelMap, oddPartMap, kernel.map, Category.assoc, kernel.lift_ι,
    kernel.lift_ι_assoc]
  rw [fibreModel_naturality k u π π' g h e]

/-- A good model computes the odd germs. -/
theorem bijective_homologyMap_oddModelMap (h2 : (2 : k) ≠ 0) (π : q.left ⟶ D)
    (w : τ.left ≫ π = π ≫ σ) (hσ : σ ≫ σ = 𝟙 D) (hτ : τ ≫ τ = 𝟙 q)
    [QuasiIso (fibreModel k u π)] (j : ℤ) :
    Function.Bijective (HomologicalComplex.homologyMap (oddModelMap k u π w) j) :=
  bijective_homologyMap_oddMap h2 (involutive_map k D σ hσ)
    (by rw [← Functor.map_comp, ← op_comp, hτ, op_id, CategoryTheory.Functor.map_id])
    (fibreModel k u π) _ (fibreModel_naturality k u π π τ σ w).symm (kernel.lift_ι _ _ _) j

end OddModel

section Power

/-- The complex roots of unity of order dividing `m`. -/
abbrev roots (m : ℕ) : TopCat.{0} := TopCat.of {s : ℂ // s ^ m = 1}

/-- There are finitely many roots of unity of a given order. -/
theorem finite_roots (m : ℕ) [NeZero m] : Finite {s : ℂ // s ^ m = 1} :=
  Finite.of_injective (fun s => (⟨s.1, (Polynomial.mem_nthRootsFinset (NeZero.pos m) 1).2 s.2⟩ :
      Polynomial.nthRootsFinset m (1 : ℂ))) fun _ _ h =>
    Subtype.ext (congrArg (fun z => z.1) h)

attribute [local instance] finite_roots

/-- There are `m` roots of unity of order dividing `m`. -/
theorem card_roots (m : ℕ) [NeZero m] : Nat.card {s : ℂ // s ^ m = 1} = m := by
  rw [Nat.card_congr (Equiv.subtypeEquivRight (q := fun s => s ∈ Polynomial.nthRootsFinset m (1 : ℂ))
    fun s => (Polynomial.mem_nthRootsFinset (NeZero.pos m) 1).symm), Nat.card_eq_finsetCard,
    (Complex.isPrimitiveRoot_exp m (NeZero.ne m)).card_nthRootsFinset]

/-- The change of sign of the roots of order two. -/
def negRoot : roots 2 ⟶ roots 2 :=
  TopCat.ofHom ⟨fun s => ⟨-s.1, by rw [neg_sq]; exact s.2⟩, by fun_prop⟩

/-- The signs and the roots of order `m`, the components of the model of the nearby cover. -/
abbrev signRoots (m : ℕ) : TopCat.{0} := TopCat.of (↑(roots 2) × ↑(roots m))

/-- The change of sign. -/
def negSignRoot (m : ℕ) : signRoots m ⟶ signRoots m :=
  TopCat.ofHom ⟨fun p => (negRoot p.1, p.2), by fun_prop⟩

/-- Changing a sign twice does nothing. -/
theorem negRoot_negRoot : negRoot ≫ negRoot = 𝟙 _ := by
  ext s
  show -(-s.1) = s.1
  exact neg_neg s.1

/-- Changing the sign of a pair twice does nothing. -/
theorem negSignRoot_negSignRoot (m : ℕ) : negSignRoot m ≫ negSignRoot m = 𝟙 _ := by
  ext p
  · exact congrArg Subtype.val (ConcreteCategory.congr_hom negRoot_negRoot p.1)
  · rfl

/-- The root `1`. -/
def posRoot : roots 2 := ⟨1, one_pow 2⟩

/-- A square root of one is a sign. -/
theorem roots_two_cases (s : roots 2) : s = posRoot ∨ s = negRoot posRoot := by
  rcases sq_eq_one_iff.1 s.2 with h | h
  · exact Or.inl (Subtype.ext h)
  · exact Or.inr (Subtype.ext h)

/-- The two signs differ. -/
theorem negRoot_posRoot_ne : negRoot posRoot ≠ posRoot := fun h => by
  have : (-1 : ℂ) = 1 := congrArg Subtype.val h
  norm_num at this

/-- Odd functions on two signs are their value at `1`. -/
theorem finrank_oddFunctions_roots : Module.finrank k (oddFunctions k (roots 2) negRoot) = 1 := by
  let e : oddFunctions k (roots 2) negRoot →ₗ[k] k :=
    (LinearMap.proj posRoot).comp (Submodule.subtype _)
  refine (LinearEquiv.ofBijective e ⟨fun a b h => ?_, fun c => ?_⟩).finrank_eq.trans
    (Module.finrank_self k)
  · apply Subtype.ext
    funext s
    rcases roots_two_cases s with rfl | rfl
    · exact h
    · exact (a.2 _).trans ((congrArg Neg.neg h).trans (b.2 _).symm)
  · classical
    refine ⟨⟨fun s => if s = posRoot then c else -c, fun s => ?_⟩, if_pos rfl⟩
    change (if negRoot s = posRoot then c else -c) = -(if s = posRoot then c else -c)
    have hn : negRoot (negRoot posRoot) = posRoot :=
      ConcreteCategory.congr_hom negRoot_negRoot posRoot
    rcases roots_two_cases s with rfl | rfl
    · rw [if_pos rfl, if_neg negRoot_posRoot_ne]
    · rw [if_pos hn, if_neg negRoot_posRoot_ne, neg_neg]

/-- Odd functions on signs and roots are their values at the roots with sign `1`. -/
theorem finrank_oddFunctions_signRoots (m : ℕ) [NeZero m] :
    Module.finrank k (oddFunctions k (signRoots m) (negSignRoot m)) = m := by
  let e : oddFunctions k (signRoots m) (negSignRoot m) →ₗ[k] (roots m → k) :=
    (LinearMap.funLeft k k fun z : roots m => ((posRoot, z) : signRoots m)).comp
      (Submodule.subtype _)
  have := Fintype.ofFinite {s : ℂ // s ^ m = 1}
  refine (LinearEquiv.ofBijective e ⟨fun a b h => ?_, fun c => ?_⟩).finrank_eq.trans
    ((Module.finrank_pi k).trans ((Nat.card_eq_fintype_card).symm.trans (card_roots m)))
  · apply Subtype.ext
    funext ⟨s, z⟩
    rcases roots_two_cases s with rfl | rfl
    · exact congrFun h z
    · exact (a.2 (posRoot, z)).trans ((congrArg Neg.neg (congrFun h z)).trans (b.2 _).symm)
  · classical
    refine ⟨⟨fun p => if p.1 = posRoot then c p.2 else -c p.2, fun p => ?_⟩, funext fun z => if_pos rfl⟩
    obtain ⟨s, z⟩ := p
    change (if negRoot s = posRoot then c z else -c z) = -(if s = posRoot then c z else -c z)
    have hn : negRoot (negRoot posRoot) = posRoot :=
      ConcreteCategory.congr_hom negRoot_negRoot posRoot
    rcases roots_two_cases s with rfl | rfl
    · rw [if_pos rfl, if_neg negRoot_posRoot_ne]
    · rw [if_pos hn, if_neg negRoot_posRoot_ne, neg_neg]

/-- The plane. -/
abbrev plane : TopCat.{0} := TopCat.of ℂ

/-- The point as a space over the plane at the origin. -/
def origin : TopCat.of PUnit.{1} ⟶ plane := TopCat.ofHom (ContinuousMap.const _ 0)

/-- The constant function one. -/
abbrev one : plane → ℂ := fun _ => 1

/-- The sign of a point of the trivial double cover. -/
def signProj : (sqrtCover (U := plane) one).left ⟶ roots 2 :=
  TopCat.ofHom ⟨fun p => ⟨p.1.2, p.2⟩, by fun_prop⟩

/-- The model of the cover of the non-zero locus of `z ^ m`: sign and root. -/
def rootProj (m : ℕ) [NeZero m] :
    (logSqrtCover (U := plane) (fun z : ℂ => z ^ m) one).left ⟶ signRoots m :=
  TopCat.ofHom ⟨fun p => (⟨p.1.2.1, p.2.1⟩, ⟨(show ℂ from p.1.1) * Complex.exp (-p.1.2.2 / m), by
    rw [mul_pow, ← Complex.exp_nat_mul, mul_div_cancel₀ _ (NeZero.ne (m : ℂ)), Complex.exp_neg,
      p.2.2]
    exact mul_inv_cancel₀ fun h => Complex.exp_ne_zero p.1.2.2 (p.2.2.trans h)⟩), by fun_prop⟩

/-- The disc of radius `ε` about the origin. -/
abbrev disc (ε : ℝ) : Opens plane := ⟨Metric.ball (0 : ℂ) ε, Metric.isOpen_ball⟩

/-- A disc deformation retracts to its centre, sheet by sheet. -/
theorem bijective_signProj {ε : ℝ} (hε : 0 < ε) (n : ℕ) :
    Function.Bijective (singularCohomologyB.map k k n (projOn signProj (disc ε)).hom) := by
  let sec : C(roots 2, ((preimageSpaces plane).obj (sqrtCover one)).obj (disc ε)) :=
    ⟨fun s => ⟨⟨((0 : ℂ), s.1), s.2⟩, Metric.mem_ball_self hε⟩, by fun_prop⟩
  have hmem : ∀ (t : unitInterval) (z : ℂ), z ∈ Metric.ball (0 : ℂ) ε →
      ((t : ℝ) : ℂ) * z ∈ Metric.ball (0 : ℂ) ε := fun t z hz => by
    rw [mem_ball_zero_iff] at hz ⊢
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg t.2.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) t.2.2).trans_lt hz
  refine (singularCohomologyB.equivOfHomotopyEquiv k k n
    { toFun := (projOn signProj (disc ε)).hom
      invFun := sec
      left_inv := ⟨{
        toFun := fun p => ⟨⟨((p.1 : ℝ) * (show ℂ from p.2.1.1.1), p.2.1.1.2), p.2.1.2⟩, hmem p.1 _ p.2.2⟩
        continuous_toFun := by fun_prop
        map_zero_left := fun z => ?_
        map_one_left := fun z => ?_ }⟩
      right_inv := ⟨(ContinuousMap.Homotopy.refl _).cast rfl (ContinuousMap.ext fun _ => rfl)⟩ }).bijective
  · exact Subtype.ext (Subtype.ext (Prod.ext (by simp; rfl) rfl))
  · exact Subtype.ext (Subtype.ext (Prod.ext (by simp) rfl))

/-- The logarithms of the powers on a disc fall into contractible pieces, one for each root. -/
theorem bijective_rootProj (m : ℕ) [NeZero m] {ε : ℝ} (hε : 0 < ε) (n : ℕ) :
    Function.Bijective (singularCohomologyB.map k k n (projOn (rootProj m) (disc ε)).hom) := by
  let w₀ : ℂ := ((m * (Real.log ε - 1) : ℝ) : ℂ)
  have hm : (0 : ℝ) < m := Nat.cast_pos.2 (NeZero.pos m)
  have hmem : ∀ (ζ : roots m) (w : ℂ), w.re < m * Real.log ε →
      ζ.1 * Complex.exp (w / m) ∈ Metric.ball (0 : ℂ) ε := fun ζ w hw => by
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_eq_one_of_pow_eq_one ζ.2 (NeZero.ne m), one_mul,
      Complex.norm_exp, Complex.div_natCast_re, ← Real.lt_log_iff_exp_lt hε, div_lt_iff₀ hm]
    linarith
  have hexp : ∀ (ζ : roots m) (w : ℂ), Complex.exp w = (ζ.1 * Complex.exp (w / m)) ^ m :=
    fun ζ w => by
      rw [mul_pow, ζ.2, one_mul, ← Complex.exp_nat_mul, mul_div_cancel₀ _ (NeZero.ne (m : ℂ))]
  have hre : ∀ z : ((preimageSpaces plane).obj
      (logSqrtCover (fun z : ℂ => z ^ m) one)).obj (disc ε), z.1.1.2.2.re < m * Real.log ε := by
    intro z
    have h1 : Real.exp z.1.1.2.2.re < ε ^ m := by
      rw [← Complex.norm_exp, z.1.2.2, norm_pow]
      exact pow_lt_pow_left₀ (mem_ball_zero_iff.1 z.2) (norm_nonneg _) (NeZero.ne m)
    rw [← Real.log_pow]
    exact (Real.lt_log_iff_exp_lt (pow_pos hε m)).2 h1
  have hw₀ : w₀.re < m * Real.log ε := by
    simp only [w₀, Complex.ofReal_re]
    nlinarith
  let sec : C(signRoots m, ((preimageSpaces plane).obj
      (logSqrtCover (fun z : ℂ => z ^ m) one)).obj (disc ε)) :=
    ⟨fun p => ⟨⟨(p.2.1 * Complex.exp (w₀ / m), p.1.1, w₀), p.1.2, hexp p.2 w₀⟩, hmem p.2 w₀ hw₀⟩,
      by fun_prop⟩
  refine (singularCohomologyB.equivOfHomotopyEquiv k k n
    { toFun := (projOn (rootProj m) (disc ε)).hom
      invFun := sec
      left_inv := ⟨{
        toFun := fun p => ⟨⟨((rootProj m p.2.1).2.1 *
            Complex.exp (((p.1 : ℝ) * p.2.1.1.2.2 + (1 - (p.1 : ℝ)) * w₀) / m), p.2.1.1.2.1,
            (p.1 : ℝ) * p.2.1.1.2.2 + (1 - (p.1 : ℝ)) * w₀), p.2.1.2.1, hexp _ _⟩, hmem _ _ ?_⟩
        continuous_toFun := by fun_prop
        map_zero_left := fun z => ?_
        map_one_left := fun z => ?_ }⟩
      right_inv := ⟨(ContinuousMap.Homotopy.refl _).cast rfl
        (ContinuousMap.ext fun p => Prod.ext rfl (Subtype.ext ?_))⟩ }).bijective
  · simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      sub_zero, Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im]
    have := hre p.2
    have h0 := p.1.2.1
    have h1 := p.1.2.2
    rcases h0.eq_or_lt with h0 | h0
    · rw [← h0]; simpa using hw₀
    · nlinarith
  · refine Subtype.ext (Subtype.ext ?_)
    simp
    rfl
  · refine Subtype.ext (Subtype.ext (Prod.ext ?_ (Prod.ext rfl (by simp))))
    show (show ℂ from z.1.1.1) * Complex.exp (-z.1.1.2.2 / m) * Complex.exp _ = _
    rw [mul_assoc, ← Complex.exp_add]
    simp [neg_div]
  · show p.2.1 * Complex.exp (w₀ / m) * Complex.exp (-w₀ / m) = p.2.1
    rw [mul_assoc, ← Complex.exp_add]
    simp [neg_div]

end Power

section Milnor

attribute [local instance] finite_roots moduleStalk_additive

open HomologicalComplex (homologyMap)

/-- Discs are cofinal among neighbourhoods of the origin. -/
theorem exists_disc_le (W : Opens plane) (hW : (0 : ℂ) ∈ W) :
    ∃ ε > 0, disc ε ≤ W := by
  obtain ⟨ε, hε, h⟩ := Metric.isOpen_iff.1 W.2 (0 : ℂ) hW
  exact ⟨ε, hε, h⟩

/-- The signs compute the germs of the trivial double cover at the origin. -/
theorem quasiIso_signProj : QuasiIso (fibreModel k (U := plane) (0 : ℂ) signProj) :=
  quasiIso_fibreModel k _ _ fun W hW =>
    let ⟨ε, hε, h⟩ := exists_disc_le W hW
    ⟨disc ε, h, Metric.mem_ball_self hε, bijective_signProj k hε⟩

attribute [local instance] quasiIso_signProj

/-- Signs and roots compute the nearby germs of a power at the origin. -/
theorem quasiIso_rootProj (m : ℕ) [NeZero m] :
    QuasiIso (fibreModel k (U := plane) (0 : ℂ) (rootProj m)) :=
  quasiIso_fibreModel k _ _ fun W hW =>
    let ⟨ε, hε, h⟩ := exists_disc_le W hW
    ⟨disc ε, h, Metric.mem_ball_self hε, bijective_rootProj k m hε⟩

attribute [local instance] quasiIso_rootProj

/-- The dimension of the cone of a map injective in homology. -/
theorem finrank_homology_mappingCone {K L : CochainComplex (ModuleCat.{0} k) ℤ} (f : K ⟶ L)
    (h : ∀ j, Function.Injective (homologyMap f j)) (j : ℤ)
    [Module.Finite k (L.homology j)] :
    Module.finrank k ((CochainComplex.mappingCone f).homology j) =
      Module.finrank k (L.homology j) - Module.finrank k (K.homology j) := by
  let g := (homologyMap (CochainComplex.mappingCone.inr f) j).hom
  have hk : LinearMap.ker g = LinearMap.range (homologyMap f j).hom := by
    ext c
    exact (homologyMap_coneInr_eq_zero_iff f j c).trans Iff.rfl
  have := g.finrank_range_add_finrank_ker
  rw [hk, LinearMap.finrank_range_of_inj (h j),
    LinearMap.range_eq_top.2 (surjective_homologyMap_coneInr f j (h (j + 1))), finrank_top] at this
  omega

/-- The power of the coordinate. -/
abbrev power (m : ℕ) : plane → ℂ := fun z : ℂ => z ^ m

/-- The classes of the germs of the trivial double cover are the odd classes of the two signs. -/
def signClassEquiv (h2 : (2 : k) ≠ 0) (j : ℤ) :
    ↥((oddPart (cochainFunctor k) (roots 2) negRoot).homology j) ≃ₗ[k]
      ↥(((stalkComplex k PUnit.unit).obj
        (oddPart (restrictedCochains k origin) (sqrtCover one) (sqrtDeck one))).homology j) :=
  (LinearEquiv.ofBijective
      (homologyMap (oddModelMap k (U := plane) (0 : ℂ) (τ := sqrtDeck one) (σ := negRoot) signProj
        rfl) j).hom
      (bijective_homologyMap_oddModelMap k _ h2 signProj rfl negRoot_negRoot
        (Over.OverMorphism.ext (by ext p; exact Subtype.ext (Prod.ext rfl (neg_neg p.1.2)))) j)).trans
    ((HomologicalComplex.homologyFunctor _ _ j).mapIso
      (stalkOddIso k origin PUnit.unit (sqrtCover one) (sqrtDeck one))).toLinearEquiv.symm

/-- The classes of the nearby germs of a power are the odd classes of signs and roots. -/
def rootClassEquiv (m : ℕ) [NeZero m] (h2 : (2 : k) ≠ 0) (j : ℤ) :
    ↥((oddPart (cochainFunctor k) (signRoots m) (negSignRoot m)).homology j) ≃ₗ[k]
      ↥(((stalkComplex k PUnit.unit).obj (oddPart (restrictedCochains k origin)
        (logSqrtCover (power m) one) (logSqrtDeck (power m) one))).homology j) :=
  (LinearEquiv.ofBijective
      (homologyMap (oddModelMap k (U := plane) (0 : ℂ) (τ := logSqrtDeck (power m) one)
        (σ := negSignRoot m) (rootProj m) rfl) j).hom
      (bijective_homologyMap_oddModelMap k _ h2 (rootProj m) rfl (negSignRoot_negSignRoot m)
        (Over.OverMorphism.ext (by
          ext p; exact Subtype.ext (Prod.ext rfl (Prod.ext (neg_neg p.1.2.1) rfl)))) j)).trans
    ((HomologicalComplex.homologyFunctor _ _ j).mapIso
      (stalkOddIso k origin PUnit.unit (logSqrtCover (power m) one)
        (logSqrtDeck (power m) one))).toLinearEquiv.symm

/-- The comparison of signs and roots forgets the root. -/
def forgetRoot (m : ℕ) : signRoots m ⟶ roots 2 := TopCat.ofHom ⟨Prod.fst, continuous_fst⟩

/-- Forgetting the root commutes with the change of sign. -/
theorem negSignRoot_forgetRoot (m : ℕ) : negSignRoot m ≫ forgetRoot m = forgetRoot m ≫ negRoot :=
  rfl

/-- The change of sheet of the trivial cover is an involution. -/
theorem sqrtDeck_sqrtDeck : sqrtDeck (U := plane) one ≫ sqrtDeck one = 𝟙 _ := by
  refine Over.OverMorphism.ext ?_
  ext p
  exact Subtype.ext (Prod.ext rfl (neg_neg p.1.2))

/-- The comparison of germs is injective on classes. -/
theorem injective_comparison_germs (m : ℕ) [NeZero m] (h2 : (2 : k) ≠ 0) (j : ℤ) :
    Function.Injective (homologyMap (oddPartMap (fibreGerms k (U := plane) (0 : ℂ))
      (logProjection (power m) one) (logSqrtDeck_comp_logProjection (power m) one)) j) := by
  have e' := congrArg (fun f => homologyMap f j) (oddModelMap_naturality k (U := plane) (0 : ℂ)
    (τ := sqrtDeck one) (τ' := logSqrtDeck (power m) one) (σ := negRoot) (σ' := negSignRoot m)
    signProj rfl (rootProj m) rfl (logProjection (power m) one)
    (logSqrtDeck_comp_logProjection (power m) one) (forgetRoot m) (negSignRoot_forgetRoot m) rfl)
  simp only [HomologicalComplex.homologyMap_comp] at e'
  have hF := bijective_homologyMap_oddModelMap k (U := plane) (0 : ℂ) (τ := sqrtDeck one)
    (σ := negRoot) h2 signProj rfl negRoot_negRoot sqrtDeck_sqrtDeck j
  intro x y hxy
  obtain ⟨x, rfl⟩ := hF.2 x
  obtain ⟨y, rfl⟩ := hF.2 y
  refine congrArg _ (injective_homologyMap_oddModel k (roots 2) negRoot (forgetRoot m)
    (negSignRoot_forgetRoot m) (fun s => ⟨(s, ⟨1, one_pow m⟩), rfl⟩) h2 negRoot_negRoot j ?_)
  refine (bijective_homologyMap_oddModelMap k (U := plane) (0 : ℂ)
    (τ := logSqrtDeck (power m) one) (σ := negSignRoot m) h2 (rootProj m) rfl
    (negSignRoot_negSignRoot m) (Over.OverMorphism.ext (by
      ext p; exact Subtype.ext (Prod.ext rfl (Prod.ext (neg_neg p.1.2.1) rfl)))) j).1 ?_
  exact (ConcreteCategory.congr_hom e' x).symm.trans (hxy.trans (ConcreteCategory.congr_hom e' y))

/-- The comparison is injective on classes of the stalk at the origin. -/
theorem injective_comparison_stalk (m : ℕ) [NeZero m] (h2 : (2 : k) ≠ 0) (j : ℤ) :
    Function.Injective (homologyMap ((stalkComplex k PUnit.unit).map
      (twistedNearbyComparison k (power m) one origin)) j) := by
  let a := stalkOddIso k origin PUnit.unit (sqrtCover (U := plane) one) (sqrtDeck one)
  let b := stalkOddIso k origin PUnit.unit (logSqrtCover (power m) one) (logSqrtDeck (power m) one)
  have e : (stalkComplex k PUnit.unit).map (twistedNearbyComparison k (power m) one origin) =
      (a.hom ≫ oddPartMap (fibreGerms k (origin PUnit.unit)) (logProjection (power m) one)
        (logSqrtDeck_comp_logProjection (power m) one)) ≫ b.inv :=
    (Iso.eq_comp_inv b).2 (stalkOddIso_naturality k origin PUnit.unit
      (logProjection (power m) one) (logSqrtDeck_comp_logProjection (power m) one))
  rw [e, HomologicalComplex.homologyMap_comp, HomologicalComplex.homologyMap_comp]
  exact fun x y hxy => (ConcreteCategory.bijective_of_isIso (homologyMap a.hom j)).1
    (injective_comparison_germs k m h2 j
      ((ConcreteCategory.bijective_of_isIso (homologyMap b.inv j)).1 hxy))

/-- The stalk of the twisted vanishing cycles of the power at the origin. -/
def stalkVanishingIso (m : ℕ) :
    (stalkComplex k PUnit.unit).obj (twistedVanishingCycles k (power m) one origin 1) ≅
      CochainComplex.mappingCone
        ((stalkComplex k PUnit.unit).map (twistedNearbyComparison k (power m) one origin)) :=
  (stalkComplex k (P := TopCat.of PUnit.{1}) PUnit.unit).mapIso
      ((shiftFunctorZero' _ ((1 : ℤ) - 1) (sub_self 1)).app
        (CochainComplex.mappingCone (twistedNearbyComparison k (power m) one origin))) ≪≫
    CochainComplex.mappingCone.mapHomologicalComplexIso _ _

/-- **The Milnor number.** The twisted vanishing cycles of `z ↦ z ^ m` at the origin of the plane,
with constant twist and `n = 1`, are `k ^ (m - 1)` in degree zero: nothing at a smooth point
(`m = 1`), and `k` at a Morse point (`m = 2`). -/
theorem finrank_homology_stalk_power (m : ℕ) [NeZero m] (h2 : (2 : k) ≠ 0) (j : ℤ) :
    Module.finrank k (((stalkComplex k PUnit.unit).obj
        (twistedVanishingCycles k (power m) one origin 1)).homology j) =
      if j = 0 then m - 1 else 0 := by
  refine ((HomologicalComplex.homologyFunctor _ _ j).mapIso
    (stalkVanishingIso k m)).toLinearEquiv.finrank_eq.trans ?_
  have hfin : Module.Finite k (oddFunctions k (signRoots m) (negSignRoot m)) := inferInstance
  by_cases hj : j = 0
  · subst hj
    have : Module.Finite k (((stalkComplex k PUnit.unit).obj (oddPart (restrictedCochains k origin)
        (logSqrtCover (power m) one) (logSqrtDeck (power m) one))).homology (0 : ℤ)) :=
      Module.Finite.equiv ((oddClassEquiv k _ _ h2 (negSignRoot_negSignRoot m)).symm.trans
        (rootClassEquiv k m h2 0))
    rw [if_pos rfl]
    refine (finrank_homology_mappingCone k _ (injective_comparison_stalk k m h2) 0).trans ?_
    rw [← (signClassEquiv k h2 0).finrank_eq, ← (rootClassEquiv k m h2 0).finrank_eq,
      (oddClassEquiv k _ _ h2 negRoot_negRoot).finrank_eq,
      (oddClassEquiv k _ _ h2 (negSignRoot_negSignRoot m)).finrank_eq,
      finrank_oddFunctions_roots, finrank_oddFunctions_signRoots]
  · rw [if_neg hj]
    have : Subsingleton ((oddPart (cochainFunctor k) (signRoots m) (negSignRoot m)).homology j) :=
      ⟨fun a b => (eq_zero_homology_oddModel k _ _ h2 (negSignRoot_negSignRoot m) hj a).trans
        (eq_zero_homology_oddModel k _ _ h2 (negSignRoot_negSignRoot m) hj b).symm⟩
    have := (rootClassEquiv k m h2 j).symm.injective.subsingleton
    refine (finrank_homology_mappingCone k _ (injective_comparison_stalk k m h2) j).trans ?_
    rw [Module.finrank_zero_of_subsingleton, Nat.zero_sub]

/-- A smooth point of the zero fibre has no vanishing cycles. -/
example (j : ℤ) : Module.finrank ℚ (((stalkComplex ℚ PUnit.unit).obj
    (twistedVanishingCycles ℚ (power 1) one origin 1)).homology j) = 0 := by
  rw [finrank_homology_stalk_power ℚ 1 two_ne_zero]
  simp

/-- The Morse function `z ^ 2` has the field in degree zero. -/
theorem finrank_homology_stalk_morse (j : ℤ) : Module.finrank ℚ (((stalkComplex ℚ PUnit.unit).obj
    (twistedVanishingCycles ℚ (power 2) one origin 1)).homology j) = if j = 0 then 1 else 0 :=
  finrank_homology_stalk_power ℚ 2 two_ne_zero j

end Milnor

section Point

attribute [local instance] finite_roots moduleStalk_additive

/-- The point. -/
abbrev point : TopCat.{0} := TopCat.of PUnit.{1}

/-- The sign of a point of the trivial double cover of the point. -/
def pointSign : (sqrtCover (U := point) fun _ => 1).left ⟶ roots 2 :=
  TopCat.ofHom ⟨fun p => ⟨p.1.2, p.2⟩, by fun_prop⟩

/-- The signs compute the germs of the trivial double cover of the point. -/
theorem quasiIso_pointSign : QuasiIso (fibreModel k (U := point) PUnit.unit pointSign) :=
  quasiIso_fibreModel k _ _ fun W hW => ⟨W, le_rfl, hW, fun n => by
    let e : ((preimageSpaces point).obj (sqrtCover fun _ => 1)).obj W ≃ₜ roots 2 :=
      { toFun := fun z => (projOn pointSign W).hom z
        invFun := fun s => ⟨⟨(PUnit.unit, s.1), s.2⟩, hW⟩
        left_inv := fun z => Subtype.ext (Subtype.ext (Prod.ext rfl rfl))
        right_inv := fun s => rfl
        continuous_toFun := (projOn pointSign W).hom.continuous
        continuous_invFun := by fun_prop }
    exact (singularCohomologyB.equivOfHomotopyEquiv k k n e.toHomotopyEquiv).bijective⟩

attribute [local instance] quasiIso_pointSign

/-- **A point.** For `f = 0` and constant twist on a point the value is `k` in degree `-n`. -/
theorem finrank_homology_stalk_point (h2 : (2 : k) ≠ 0) (n j : ℤ) :
    Module.finrank k (((stalkComplex k (P := point) PUnit.unit).obj
        (twistedVanishingCycles k (fun _ => 0) (fun _ => 1) (𝟙 point) n)).homology j) =
      if j = -n then 1 else 0 := by
  obtain ⟨e⟩ := twistedVanishingCycles_zero k (U := point) (fun _ => 1) (𝟙 point) n
  let O := oddPart (restrictedCochains k (𝟙 point)) (sqrtCover fun _ => 1) (sqrtDeck fun _ => 1)
  let A := (stalkComplex k (P := point) PUnit.unit).obj O
  have h1 := ((HomologicalComplex.homologyFunctor _ _ j).mapIso
    ((stalkComplex k (P := point) PUnit.unit).mapIso e ≪≫
      (((moduleStalk k (X := point) PUnit.unit).mapHomologicalComplex
        (ComplexShape.up ℤ)).commShiftIso n).app O) ≪≫
      (((HomologicalComplex.homologyFunctor (ModuleCat.{0} k) (ComplexShape.up ℤ) 0).shiftIso n j
        (n + j) rfl).app A)).toLinearEquiv.finrank_eq
  refine h1.trans ?_
  have hF : ∀ l, Function.Bijective (HomologicalComplex.homologyMap (oddModelMap k (U := point)
      PUnit.unit (τ := sqrtDeck fun _ => 1) (σ := negRoot) pointSign rfl) l) := fun l =>
    bijective_homologyMap_oddModelMap k (U := point) PUnit.unit h2 pointSign rfl negRoot_negRoot
      (Over.OverMorphism.ext (by ext p; exact Subtype.ext (Prod.ext rfl (neg_neg p.1.2)))) l
  have he : Module.finrank k (A.homology (n + j)) =
      Module.finrank k ((oddPart (cochainFunctor k) (roots 2) negRoot).homology (n + j)) :=
    (((HomologicalComplex.homologyFunctor _ _ (n + j)).mapIso
      (stalkOddIso k (𝟙 point) PUnit.unit _ (sqrtDeck fun _ => 1))).toLinearEquiv.finrank_eq).trans
      (LinearEquiv.ofBijective _ (hF (n + j))).finrank_eq.symm
  refine Eq.trans ?_ (he.trans ?_)
  · rfl
  by_cases hj : j = -n
  · subst hj
    rw [if_pos rfl, add_neg_cancel, (oddClassEquiv k _ _ h2 negRoot_negRoot).finrank_eq,
      finrank_oddFunctions_roots]
  · rw [if_neg hj]
    have hj' : n + j ≠ 0 := by omega
    have : Subsingleton ((oddPart (cochainFunctor k) (roots 2) negRoot).homology (n + j)) :=
      ⟨fun a b => (eq_zero_homology_oddModel k _ _ h2 negRoot_negRoot hj' a).trans
        (eq_zero_homology_oddModel k _ _ h2 negRoot_negRoot hj' b).symm⟩
    exact Module.finrank_zero_of_subsingleton

end Point

section Circle

attribute [local instance] finite_roots

open SingularSimplex (vertexAt exists_vertexAt)

variable {q : Over U}

variable (i : P ⟶ U) (x : P)

/-- Two values with one germ agree over the point. -/
theorem cochainValue_eq_of_germ {V V' : Opens U} (hV : i x ∈ V) (hV' : i x ∈ V')
    (a : (((cochainPresheaf k U).obj (op q)).X 0).obj (op V))
    (b : (((cochainPresheaf k U).obj (op q)).X 0).obj (op V'))
    (h : ((restrictedSheafify k i).obj _).presheaf.germ ((Opens.map i).obj V) x hV
        (sheafifiedSection k i _ V a) =
      ((restrictedSheafify k i).obj _).presheaf.germ ((Opens.map i).obj V') x hV'
        (sheafifiedSection k i _ V' b))
    (p : q.left) (hp : q.hom p = i x) :
    cochainValue k V a p (hp ▸ hV) = cochainValue k V' b p (hp ▸ hV') := by
  rw [germ_sheafifiedSection, germ_sheafifiedSection] at h
  have := isIso_sheafifiedStalkHom k i (((cochainPresheaf k U).obj (op q)).X 0) x
  obtain ⟨W, hW, i₁, i₂, he⟩ := TopCat.Presheaf.germ_eq _ (i x) hV hV' a b
    (((ConcreteCategory.isIso_iff_bijective _).1 this).1 h)
  have := congrArg (fun c => cochainValue k W c p (hp ▸ hW)) he
  exact (cochainValue_res k i₁.le a p _).symm.trans (this.trans (cochainValue_res k i₂.le b p _))

/-- The presheaf of cochains of degree `j` of the inverse images. -/
abbrev cochainsIn (q : Over U) (j : ℤ) : U.Presheaf (ModuleCat.{0} k) :=
  ((cochainPresheaf k U).obj (op q)).X j

/-- Germs of sections given by values commute with maps of presheaves. -/
theorem germ_section_map {F F' : U.Presheaf (ModuleCat.{0} k)} (η : F ⟶ F') (V : Opens U) (u : U)
    (hu : u ∈ V) (a : F.obj (op V))
    (t : ((restrictedSheafify k (𝟙 U)).obj F).presheaf.obj (op ⊤))
    (h : ((restrictedSheafify k (𝟙 U)).obj F).presheaf.germ ((Opens.map (𝟙 U)).obj V) u hu
        (sheafifiedSection k (𝟙 U) F V a) =
      ((restrictedSheafify k (𝟙 U)).obj F).presheaf.germ ⊤ u trivial t) :
    ((restrictedSheafify k (𝟙 U)).obj F').presheaf.germ ((Opens.map (𝟙 U)).obj V) u hu
        (sheafifiedSection k (𝟙 U) F' V (η.app (op V) a)) =
      ((restrictedSheafify k (𝟙 U)).obj F').presheaf.germ ⊤ u trivial
        (((restrictedSheafify k (𝟙 U)).map η).hom.app (op ⊤) t) := by
  rw [← map_sheafifiedSection]
  refine (TopCat.Presheaf.stalkFunctor_map_germ_apply _ u _ _ _).symm.trans ?_
  rw [h]
  exact TopCat.Presheaf.stalkFunctor_map_germ_apply _ u _ _ _

/-- Sections with one germ at a point have the same germs nearby. -/
theorem eventually_germ_eq (G : U.Sheaf (ModuleCat.{0} k)) (V : Opens U) (u : U) (hu : u ∈ V)
    (y : G.presheaf.obj (op V)) (t : G.presheaf.obj (op ⊤))
    (h : G.presheaf.germ V u hu y = G.presheaf.germ ⊤ u trivial t) :
    ∃ (O : Opens U) (hO : O ≤ V), u ∈ O ∧ ∀ (v : U) (hv : v ∈ O),
      G.presheaf.germ V v (hO hv) y = G.presheaf.germ ⊤ v trivial t := by
  obtain ⟨O, huO, i₁, i₂, he⟩ := G.presheaf.germ_eq u hu (Opens.mem_top u) y t h
  refine ⟨O, i₁.le, huO, fun v hv => ?_⟩
  rw [← G.presheaf.germ_res_apply i₁ v hv y, he, G.presheaf.germ_res_apply i₂ v hv t]

/-- A global cocycle of degree zero which is odd is zero if every odd function constant along short
paths is. -/
theorem eq_zero_of_global_cocycle (τ : q ⟶ q)
    (hsmall : ∀ g : q.left → k, (∀ p, g (τ.left p) = -g p) →
      (∀ p, ∃ V : Opens U, q.hom p ∈ V ∧ ∀ W ≤ V, ∀ (a b : q.left) (ha : q.hom a ∈ W)
        (hb : q.hom b ∈ W), Joined (X := ↥(((preimageSpaces U).obj q).obj W)) ⟨a, ha⟩ ⟨b, hb⟩ →
          g a = g b) → g = 0)
    (t : ((restrictedSheafify k (𝟙 U)).obj (cochainsIn k q 0)).presheaf.obj (op ⊤))
    (ht : ((restrictedSheafify k (𝟙 U)).map (((cochainPresheaf k U).obj (op q)).d 0 1)).hom.app
      (op ⊤) t = 0)
    (hodd : ((restrictedSheafify k (𝟙 U)).map (((cochainPresheaf k U).map τ.op).f 0)).hom.app
      (op ⊤) t = -t) : t = 0 := by
  let F := fun j => cochainsIn k q j
  choose V hV a ha using fun u : U => exists_germ_sheafifiedSection_eq (k := k) (i := 𝟙 U) (F 0) u
    (((restrictedSheafify k (𝟙 U)).obj (F 0)).presheaf.germ ⊤ u trivial t)
  let g : q.left → k := fun p => cochainValue k (V (q.hom p)) (a (q.hom p)) p (hV _)
  have hg : g = 0 := by
    refine hsmall g (fun p => ?_) fun p => ?_
    · have hw : q.hom (τ.left p) = q.hom p := ConcreteCategory.congr_hom (Over.w τ) p
      have h1 := cochainValue_eq_of_germ k (𝟙 U) (q.hom p) (hw ▸ hV (q.hom (τ.left p))) (hV (q.hom p))
        (a (q.hom (τ.left p))) (a (q.hom p)) (by
          have key : ∀ v (e : v = q.hom p), ((restrictedSheafify k (𝟙 U)).obj (F 0)).presheaf.germ
              ((Opens.map (𝟙 U)).obj (V v)) (q.hom p) (e ▸ hV v)
              (sheafifiedSection k (𝟙 U) (F 0) (V v) (a v)) =
              ((restrictedSheafify k (𝟙 U)).obj (F 0)).presheaf.germ ⊤ (q.hom p) trivial t := by
            rintro v rfl
            exact ha _
          exact (key _ hw).trans (ha _).symm) (τ.left p) hw
      refine h1.trans ((cochainValue_map k τ _ (a (q.hom p)) p (hV _)).symm.trans ?_)
      let b := ((((cochainPresheaf k U).map τ.op).f 0).app (op (V (q.hom p)))) (a (q.hom p))
      have hb : ((restrictedSheafify k (𝟙 U)).obj (F 0)).presheaf.germ
          ((Opens.map (𝟙 U)).obj (V (q.hom p))) (q.hom p) (hV (q.hom p))
          (sheafifiedSection k (𝟙 U) (F 0) (V (q.hom p)) b) =
          ((restrictedSheafify k (𝟙 U)).obj (F 0)).presheaf.germ
          ((Opens.map (𝟙 U)).obj (V (q.hom p))) (q.hom p) (hV (q.hom p))
          (sheafifiedSection k (𝟙 U) (F 0) (V (q.hom p)) (-(a (q.hom p)))) := by
        refine (germ_section_map k _ _ _ _ _ t (ha (q.hom p))).trans ?_
        rw [hodd]
        erw [map_neg, map_neg, map_neg]
        rw [ha]
      exact (cochainValue_eq_of_germ k (𝟙 U) (q.hom p) (hV (q.hom p)) (hV (q.hom p)) b _ hb p rfl).trans
        (congrFun (map_neg (cochainFunctorXEquiv k _ 0) _) _)
    · let u := q.hom p
      obtain ⟨O, hOV, huO, he⟩ := eventually_germ_eq k ((restrictedSheafify k (𝟙 U)).obj (F 0))
        ((Opens.map (𝟙 U)).obj (V u)) u (hV u) _ t (ha u)
      have hd : ((restrictedSheafify k (𝟙 U)).obj (F 1)).presheaf.germ _ u (hV u)
          (sheafifiedSection k (𝟙 U) (F 1) (V u)
            ((((cochainPresheaf k U).obj (op q)).d 0 1).app (op (V u)) (a u))) = 0 := by
        refine (germ_section_map k _ _ _ _ _ t (ha u)).trans ?_
        rw [ht, map_zero]
      obtain ⟨W₀, hW₀, huW, hz⟩ := (germ_sheafifiedSection_eq_zero_iff (k := k) (i := 𝟙 U) (F 1) (V u) (hV u) _).1 hd
      refine ⟨W₀ ⊓ O, ⟨huW, huO⟩, fun W hW c e hc he' hj => ?_⟩
      have hgW : ∀ (c : q.left) (hc : q.hom c ∈ W),
          g c = cochainValue k (V u) (a u) c (hW₀ (hW hc).1) := fun c hc => by
        refine cochainValue_eq_of_germ k (𝟙 U) (q.hom c) (hV _) (hW₀ (hW hc).1) _ (a u) ?_ c rfl
        exact (ha _).trans (he (q.hom c) (hW hc).2).symm
      rw [hgW c hc, hgW e he', ← cochainValue_res k (hW.trans (inf_le_left.trans hW₀)) (a u) c hc,
        ← cochainValue_res k (hW.trans (inf_le_left.trans hW₀)) (a u) e he']
      refine cochainValue_eq_of_joined k _ ?_ c e hc he' hj
      refine (ConcreteCategory.congr_hom ((((cochainPresheaf k U).obj (op q)).d 0 1).naturality
        (homOfLE (hW.trans (inf_le_left.trans hW₀))).op) (a u)).trans ?_
      have e1 := congrArg (fun z => (F 1).map (homOfLE (hW.trans inf_le_left)).op z) hz
      simp only [map_zero] at e1
      refine Eq.trans ?_ e1
      exact ConcreteCategory.congr_hom ((F 1).map_comp (homOfLE hW₀).op
        (homOfLE (hW.trans inf_le_left)).op) _
  have hz : t = 0 := by
    refine TopCat.Presheaf.section_ext ((restrictedSheafify k (𝟙 U)).obj (F 0)) ⊤ _ _ fun u _ => ?_
    rw [map_zero]
    refine (ha u).symm.trans
      ((germ_sheafifiedSection_eq_zero_iff (k := k) (i := 𝟙 U) (F 0) (V u) (hV u) (a u)).2 ?_)
    obtain ⟨O, hOV, huO, he⟩ := eventually_germ_eq k ((restrictedSheafify k (𝟙 U)).obj (F 0))
      ((Opens.map (𝟙 U)).obj (V u)) u (hV u) _ t (ha u)
    refine ⟨V u ⊓ O, inf_le_left, ⟨hV u, huO⟩, ?_⟩
    refine cochain_ext_value k _ 0 fun c hc => Eq.trans ?_ (cochainValue_zero k _ c hc).symm
    refine (cochainValue_res k inf_le_left (a u) c hc).trans ?_
    refine Eq.trans ?_ (congrFun hg c)
    refine (cochainValue_eq_of_germ k (𝟙 U) (q.hom c) (hV _) hc.1 _ (a u) ?_ c rfl).symm
    exact (ha _).trans (he (q.hom c) hc.2).symm
  exact hz

/-- A global odd cycle of degree zero is zero if every odd function constant along short paths
is. -/
theorem eq_zero_of_cycle (τ : q ⟶ q)
    (hsmall : ∀ g : q.left → k, (∀ p, g (τ.left p) = -g p) →
      (∀ p, ∃ V : Opens U, q.hom p ∈ V ∧ ∀ W ≤ V, ∀ (a b : q.left) (ha : q.hom a ∈ W)
        (hb : q.hom b ∈ W), Joined (X := ↥(((preimageSpaces U).obj q).obj W)) ⟨a, ha⟩ ⟨b, hb⟩ →
          g a = g b) → g = 0)
    (s : ((globalComplex k U).obj (oddPart (restrictedCochains k (𝟙 U)) q τ)).X 0)
    (hs : ((globalComplex k U).obj (oddPart (restrictedCochains k (𝟙 U)) q τ)).d 0 1 s = 0) :
    s = 0 := by
  let κ := kernel.ι (𝟙 ((restrictedCochains k (𝟙 U)).obj (op q)) +
    (restrictedCochains k (𝟙 U)).map τ.op)
  have h : κ ≫ (restrictedCochains k (𝟙 U)).map τ.op = -κ :=
    eq_neg_of_add_eq_zero_right (by
      have := kernel.condition (𝟙 ((restrictedCochains k (𝟙 U)).obj (op q)) +
        (restrictedCochains k (𝟙 U)).map τ.op)
      rwa [Preadditive.comp_add, Category.comp_id] at this)
  have h0 := eq_zero_of_global_cocycle k τ hsmall (((globalComplex k U).map κ).f 0 s)
    ((ConcreteCategory.congr_hom (((globalComplex k U).map κ).comm 0 1) s).trans
      ((congrArg (((globalComplex k U).map κ).f 1) hs).trans (map_zero _)))
    (ConcreteCategory.congr_hom (congrArg (fun f => (globalSections k U).map
      (HomologicalComplex.Hom.f f 0)) h) s)
  exact injective_globalComplex_map k κ 0 (h0.trans (map_zero _).symm)

/-- The circle. -/
abbrev circle : TopCat.{0} := TopCat.of _root_.Circle

/-- The coordinate of the circle. -/
abbrev coordinate : circle → ℂ := fun z : _root_.Circle => (z : ℂ)

/-- The double cover of the circle by its square roots, parametrised by the angle of the root. -/
def angle : C(ℝ, (sqrtCover (U := circle) coordinate).left) :=
  ⟨fun t => ⟨((Circle.exp (2 * t) : _root_.Circle), (Circle.exp t : ℂ)), by
    show (Circle.exp t : ℂ) ^ 2 = (Circle.exp (2 * t) : ℂ)
    rw [two_mul, Circle.exp_add, Circle.coe_mul, sq]⟩, by fun_prop⟩

/-- Every square root on the circle has an angle. -/
theorem angle_surjective : Function.Surjective angle := by
  rintro ⟨⟨z, s⟩, hs⟩
  have h1 : ‖s‖ = 1 := by
    have := congrArg norm hs
    rw [norm_pow, Circle.norm_coe] at this
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg s) two_ne_zero).1 this
  refine ⟨Complex.arg s, ?_⟩
  have h : (Circle.exp (Complex.arg s) : ℂ) = s := by
    rw [Circle.coe_exp]
    simpa [h1] using Complex.norm_mul_exp_arg_mul_I s
  refine Subtype.ext (Prod.ext ?_ h)
  refine Subtype.ext ?_
  show (Circle.exp (2 * Complex.arg s) : ℂ) = (show _root_.Circle from z)
  rw [two_mul, Circle.exp_add, Circle.coe_mul, h, ← sq]
  exact hs

/-- Half a turn of the root changes its sheet. -/
theorem angle_add_pi (t : ℝ) :
    angle (t + Real.pi) = (sqrtDeck (U := circle) coordinate).left (angle t) := by
  have hc : (Circle.exp Real.pi : ℂ) = -1 := by rw [Circle.coe_exp, Complex.exp_pi_mul_I]
  have h2 : Circle.exp (2 * Real.pi) = 1 := Circle.exp_two_pi
  refine Subtype.ext (Prod.ext ?_ ?_)
  · show Circle.exp (2 * (t + Real.pi)) = Circle.exp (2 * t)
    rw [mul_add, Circle.exp_add, h2, mul_one]
  · show (Circle.exp (t + Real.pi) : ℂ) = -(Circle.exp t : ℂ)
    rw [Circle.exp_add, Circle.coe_mul, hc, mul_neg_one]

/-- An odd function constant along short paths on the connected double cover of the circle is
zero. -/
theorem eq_zero_of_odd_circle (h2 : (2 : k) ≠ 0) (g : (sqrtCover (U := circle) coordinate).left → k)
    (hodd : ∀ p, g ((sqrtDeck (U := circle) coordinate).left p) = -g p)
    (hloc : ∀ p, ∃ V : Opens circle, (sqrtCover coordinate).hom p ∈ V ∧ ∀ W ≤ V,
      ∀ (a b : (sqrtCover coordinate).left) (ha : (sqrtCover coordinate).hom a ∈ W)
        (hb : (sqrtCover coordinate).hom b ∈ W), Joined
          (X := ↥(((preimageSpaces circle).obj (sqrtCover coordinate)).obj W)) ⟨a, ha⟩ ⟨b, hb⟩ →
          g a = g b) : g = 0 := by
  have hl : IsLocallyConstant fun t => g (angle t) := by
    rw [IsLocallyConstant.iff_exists_open]
    intro t
    obtain ⟨V, hV, h⟩ := hloc (angle t)
    obtain ⟨δ, hδ, hb⟩ := Metric.isOpen_iff.1
      (V.2.preimage (((sqrtCover coordinate).hom.hom.continuous).comp angle.continuous)) t hV
    refine ⟨Metric.ball t δ, Metric.isOpen_ball, Metric.mem_ball_self hδ, fun u hu => ?_⟩
    have hin : ∀ r : unitInterval, (1 - (r : ℝ)) * u + (r : ℝ) * t ∈ Metric.ball t δ := fun r => by
      rw [Metric.mem_ball, Real.dist_eq] at hu ⊢
      rw [show (1 - (r : ℝ)) * u + (r : ℝ) * t - t = (1 - (r : ℝ)) * (u - t) by ring, abs_mul,
        abs_of_nonneg (sub_nonneg.2 r.2.2)]
      exact (mul_le_of_le_one_left (abs_nonneg _) (by linarith [r.2.1])).trans_lt hu
    exact h V le_rfl (angle u) (angle t) (hb hu) hV
      ⟨{ toFun := fun r => ⟨angle ((1 - (r : ℝ)) * u + (r : ℝ) * t), hb (hin r)⟩
         continuous_toFun := (angle.continuous.comp (by fun_prop)).subtype_mk _
         source' := Subtype.ext (congrArg angle (by simp))
         target' := Subtype.ext (congrArg angle (by simp)) }⟩
  funext p
  obtain ⟨t, rfl⟩ := angle_surjective p
  have h : g (angle (t + Real.pi)) = g (angle t) := hl.apply_eq_of_preconnectedSpace _ _
  rw [angle_add_pi, hodd] at h
  show g (angle t) = 0
  exact (mul_eq_zero.1 (show (2 : k) * g (angle t) = 0 by linear_combination -h)).resolve_left h2

/-- For `f = 0` and `n = 0` the vanishing cycles are the odd cochains of the double cover. -/
theorem nonempty_globalIso_zero (φ : U → ℂ) :
    Nonempty ((globalComplex k U).obj (twistedVanishingCycles k (fun _ => 0) φ (𝟙 U) 0) ≅
      (globalComplex k U).obj (oddPart (restrictedCochains k (𝟙 U)) (sqrtCover φ) (sqrtDeck φ))) :=
  (twistedVanishingCycles_zero k φ (𝟙 U) 0).map fun e =>
    (globalComplex k U).mapIso (e ≪≫ (shiftFunctorZero _ ℤ).app _)

/-- **The twist by the connected double cover.** On the circle with `f = 0`, twisted by the square
root of the coordinate, there is no global cycle of degree zero. -/
theorem twisted_circle_no_global_cycle (h2 : (2 : k) ≠ 0)
    (s : ((globalComplex k circle).obj
      (twistedVanishingCycles k (fun _ => 0) coordinate (𝟙 circle) 0)).X 0)
    (hs : ((globalComplex k circle).obj
      (twistedVanishingCycles k (fun _ => 0) coordinate (𝟙 circle) 0)).d 0 1 s = 0) : s = 0 := by
  obtain ⟨e⟩ := nonempty_globalIso_zero k (U := circle) coordinate
  have := eq_zero_of_cycle k (U := circle) (q := sqrtCover coordinate) (sqrtDeck coordinate)
    (eq_zero_of_odd_circle k h2) (e.hom.f 0 s)
    ((ConcreteCategory.congr_hom (e.hom.comm 0 1) s).trans
      ((congrArg (e.hom.f 1) hs).trans (map_zero _)))
  exact (ConcreteCategory.bijective_of_isIso (e.hom.f 0)).1 (this.trans (map_zero _).symm)

/-- The sign of the root, as a number of the field. -/
def signValue (p : (sqrtCover (U := U) fun _ => 1).left) : k := if p.1.2 = 1 then 1 else -1

/-- The sign is odd. -/
theorem signValue_deck (p : (sqrtCover (U := U) fun _ => 1).left) :
    signValue k ((sqrtDeck (U := U) fun _ => 1).left p) = -signValue k p := by
  show (if -p.1.2 = 1 then (1 : k) else -1) = -(if p.1.2 = 1 then (1 : k) else -1)
  rcases sq_eq_one_iff.1 p.2 with h | h <;> simp [h, show (-1 : ℂ) ≠ 1 from by norm_num]

/-- The sign is constant along paths. -/
theorem signValue_eq_of_joined {a b : (sqrtCover (U := U) fun _ => 1).left} (h : Joined a b) :
    signValue k a = signValue k b := by
  have hc : Continuous fun z : (sqrtCover (U := U) fun _ => 1).left => (⟨z.1.2, z.2⟩ : roots 2) := by
    fun_prop
  have := eq_of_joined_of_totallyDisconnectedSpace _ _ ⟨h.somePath.map hc⟩
  rw [signValue, signValue, show a.1.2 = b.1.2 from congrArg Subtype.val this]

/-- **The constant twist.** With the trivial double cover there is a non-zero global cycle. -/
theorem constant_circle_global_cycle :
    ∃ s : ((globalComplex k circle).obj
        (twistedVanishingCycles k (fun _ => 0) (fun _ => 1) (𝟙 circle) 0)).X 0, s ≠ 0 ∧
      ((globalComplex k circle).obj
        (twistedVanishingCycles k (fun _ => 0) (fun _ => 1) (𝟙 circle) 0)).d 0 1 s = 0 := by
  obtain ⟨e⟩ := nonempty_globalIso_zero k (U := circle) fun _ => 1
  let q : Over circle := sqrtCover fun _ => 1
  let τ : q ⟶ q := sqrtDeck fun _ => 1
  let K := restrictedCochains k (𝟙 circle)
  let p₀ : q.left := ⟨((1 : _root_.Circle), (1 : ℂ)), one_pow 2⟩
  obtain ⟨t, ht, hd, hτ⟩ := exists_global_eigencycle k τ (-1) (signValue k)
    (fun p => (signValue_deck k p).trans (neg_one_mul _).symm)
    (fun _ _ h => signValue_eq_of_joined k h) p₀ (by simp [signValue, p₀])
  obtain ⟨y, hy, hdy⟩ := exists_kernel_cycle k (𝟙 (K.obj (op q)) + K.map τ.op) 0 1 t (by
    refine Eq.trans (ConcreteCategory.congr_hom ((congrArg (globalSections k circle).map
      (HomologicalComplex.add_f_apply (𝟙 (K.obj (op q))) (K.map τ.op) 0)).trans
        ((globalSections k circle).map_add)) t) ?_
    exact (congrArg₂ (fun (a b : ((globalComplex k circle).obj (K.obj (op q))).X 0) => a + b)
      (ConcreteCategory.congr_hom ((globalSections k circle).map_id ((K.obj (op q)).X 0)) t)
      (hτ.trans (neg_one_smul k t))).trans (add_neg_cancel t)) hd
  refine ⟨e.inv.f 0 y, fun hzero => ht ?_, ?_⟩
  · rw [← hy, (ConcreteCategory.bijective_of_isIso (e.inv.f 0)).1 (hzero.trans (map_zero _).symm)]
    exact map_zero _
  · exact ((ConcreteCategory.congr_hom (e.inv.comm 0 1) y).trans
      (ConcreteCategory.comp_apply _ _ y)).trans ((congrArg (e.inv.f 1) hdy).trans (map_zero _))

variable {U' P' : TopCat.{0}} {i : P ⟶ U} {i' : P' ⟶ U'} {j : P' ⟶ P} {G : U' ⟶ U}
  (h : j ≫ i = i' ≫ G) {φ : U → ℂ} {φ' : U' → ℂ} (hφ : ∀ u, φ' u = φ (G u))

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- On the shifted source a map of cones is the map of sources. -/
theorem inl_mapConeIso_map_f {C D : Type*} [Category C] [Category D] [Abelian C] [Abelian D]
    (F : C ⥤ D) [F.Additive] {K L : CochainComplex C ℤ} (g : K ⟶ L) {K' L' : CochainComplex D ℤ}
    (g' : K' ⟶ L') (a : (F.mapHomologicalComplex _).obj K ⟶ K')
    (b : (F.mapHomologicalComplex _).obj L ⟶ L')
    (w : (F.mapHomologicalComplex _).map g ≫ b = a ≫ g') (p n : ℤ) (hn : p + -1 = n) :
    F.map ((CochainComplex.mappingCone.inl g).v p n hn) ≫
        ((CochainComplex.mappingCone.mapHomologicalComplexIso g F).hom ≫
          CochainComplex.mappingCone.map _ g' a b w).f n =
      a.f p ≫ (CochainComplex.mappingCone.inl g').v p n hn := by
  simp [CochainComplex.mappingCone.mapHomologicalComplexIso, CochainComplex.mappingCone.map,
    CochainComplex.mappingCone.mapHomologicalComplexXIso_eq _ _ n p (by omega),
    Preadditive.comp_add, Preadditive.add_comp, ← Functor.map_comp_assoc]

/-- The pull-back restricted to the odd cochains of degree zero of the double cover. -/
theorem inl_pullback_f {f : U → ℂ} {f' : U' → ℂ} (hf : ∀ u, f' u = f (G u)) :
    (TopCat.Sheaf.pullback (ModuleCat.{0} k) j).map
        ((CochainComplex.mappingCone.inl (twistedNearbyComparison k f φ i)).v (0 : ℤ)
          (0 + (0 - 1)) (by omega)) ≫ (twistedVanishingCyclesPullback k h hf hφ 0).f 0 =
      (sqrtBaseChange k h hφ).f 0 ≫ (CochainComplex.mappingCone.inl
        (twistedNearbyComparison k f' φ' i')).v (0 : ℤ) (0 + (0 - 1)) (by omega) := by
  have e := inl_mapConeIso_map_f (TopCat.Sheaf.pullback (ModuleCat.{0} k) j)
    (twistedNearbyComparison k f φ i) (twistedNearbyComparison k f' φ' i')
    (sqrtBaseChange k h hφ) (logSqrtBaseChange k h hf hφ)
    (twistedNearbyComparison_baseChange k h hf hφ) 0 ((0 : ℤ) + (0 - 1)) (by omega)
  refine Eq.trans ?_ e
  refine congrArg (_ ≫ ·) ?_
  exact Category.id_comp _

/-- An element fixed by a self-map of the inverse image has fixed images. -/
theorem stalk_fixed_of_comm {P : TopCat.{0}} (j : P ⟶ P) {X Y : P.Sheaf (ModuleCat.{0} k)}
    (e : X ⟶ Y) (p : (TopCat.Sheaf.pullback (ModuleCat.{0} k) j).obj Y ⟶ Y)
    (p' : (TopCat.Sheaf.pullback (ModuleCat.{0} k) j).obj X ⟶ X)
    (w : (TopCat.Sheaf.pullback (ModuleCat.{0} k) j).map e ≫ p = p' ≫ e) (x : P)
    {b : (moduleStalk k (j x)).obj X} {b' : (moduleStalk k x).obj X}
    (hb : (moduleStalk k x).map p' (pullbackStalkHom j X x b) = b') :
    (moduleStalk k x).map p (pullbackStalkHom j Y x ((moduleStalk k (j x)).map e b)) =
      (moduleStalk k x).map e b' := by
  rw [← hb]
  let st := moduleStalk k x
  have h := ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ st.map p)
    (pullbackStalkHom_naturality j e x).symm).trans ((Category.assoc _ _ _).trans
      ((congrArg (pullbackStalkHom j X x ≫ ·) ((st.map_comp _ _).symm.trans
        ((congrArg st.map w).trans (st.map_comp _ _)))).trans (Category.assoc _ _ _).symm))))
  exact ConcreteCategory.congr_hom h b

/-- Odd cochains have no negative degrees. -/
theorem isZero_oddPart_X {U P : TopCat.{0}} (i : P ⟶ U) (q : Over U) (τ : q ⟶ q) {j : ℤ}
    (hj : j < 0) : IsZero ((oddPart (restrictedCochains k i) q τ).X j) := by
  let κ := kernel.ι (𝟙 ((restrictedCochains k i).obj (op q)) + (restrictedCochains k i).map τ.op)
  have : Mono (κ.f j) := (HomologicalComplex.eval _ _ j).map_mono κ
  exact IsZero.of_mono (κ.f j) (isZero_cochainSheaf_pullback_X k i q hj)

/-- On germs of odd values, pull-back is pull-back of values. -/
theorem stalk_sqrtBaseChange (x : P') :
    pullbackStalkHom j _ x ≫ (moduleStalk k x).map ((sqrtBaseChange k h hφ).f 0) ≫
        (moduleStalk k x).map ((kernel.ι (𝟙 ((restrictedCochains k i').obj (op (sqrtCover φ'))) +
          (restrictedCochains k i').map (sqrtDeck φ').op)).f 0) =
      (moduleStalk k (j x)).map ((kernel.ι (𝟙 ((restrictedCochains k i).obj (op (sqrtCover φ))) +
          (restrictedCochains k i).map (sqrtDeck φ).op)).f 0) ≫
        (moduleStalk k (j x)).map (((restrictedCochains k i).map (sqrtCoverMap G hφ).op).f 0) ≫
        pullbackStalkHom j _ x ≫
        (moduleStalk k x).map
          (((restrictedCochainsPullback k h).app (op (sqrtCover φ'))).f 0) := by
  let κ := kernel.ι (𝟙 ((restrictedCochains k i).obj (op (sqrtCover φ))) +
    (restrictedCochains k i).map (sqrtDeck φ).op)
  have e : sqrtBaseChange k h hφ ≫ kernel.ι _ =
      ((TopCat.Sheaf.pullback (ModuleCat.{0} k) j).mapHomologicalComplex _).map κ ≫
        ((TopCat.Sheaf.pullback (ModuleCat.{0} k) j).mapHomologicalComplex _).map
          ((restrictedCochains k i).map (sqrtCoverMap G hφ).op) ≫
        (restrictedCochainsPullback k h).app (op (sqrtCover φ')) := kernel.lift_ι _ _ _
  let st := moduleStalk k x
  refine (congrArg (pullbackStalkHom j _ x ≫ ·) ((st.map_comp _ _).symm.trans
    ((congrArg (fun u => st.map (HomologicalComplex.Hom.f u 0)) e).trans
      ((st.map_comp _ _).trans (congrArg (_ ≫ ·) (st.map_comp _ _)))))).trans ?_
  refine Eq.trans (((Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ _) (pullbackStalkHom_naturality j (κ.f 0) x))).trans (Category.assoc _ _ _)) ?_
  exact congrArg (_ ≫ ·) (((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _)
    (pullbackStalkHom_naturality j
      (((restrictedCochains k i).map (sqrtCoverMap G hφ).op).f 0) x))).trans (Category.assoc _ _ _))

/-- **Pull-back along identities keeps the cycles.** For constant twist on a point the germs in
degree zero are not all zero and pull-back along the identity fixes each, so it is neither zero
nor the negative of the identity. -/
theorem twistedVanishingCyclesPullback_point_self :
    (∃ a : (moduleStalk k PUnit.unit).obj
        ((twistedVanishingCycles k (U := point) (fun _ => 0) (fun _ => 1) (𝟙 point) 0).X 0),
      a ≠ 0) ∧
    ∀ a, (moduleStalk k PUnit.unit).map ((twistedVanishingCyclesPullback k (U := point)
        (U' := point) (i := 𝟙 point) (i' := 𝟙 point) (j := 𝟙 point) (G := 𝟙 point) rfl
        (f := fun _ => 0) (f' := fun _ => 0) (φ := fun _ => 1) (φ' := fun _ => 1) (fun _ => rfl)
        (fun _ => rfl) 0).f 0) (pullbackStalkHom (𝟙 point) _ PUnit.unit a) = a := by
  let q : Over point := sqrtCover fun _ => 1
  let x : point := PUnit.unit
  let K := restrictedCochains k (𝟙 point)
  let L := cochainFunctorXEquiv k ↥(((preimageSpaces point).obj q).obj ⊤) 0
  let v : (cochainsIn k q 0).obj (op (⊤ : Opens point)) :=
    L.symm fun σ => signValue k (TopCat.toSSetObj₀Equiv σ).1
  have hv : ∀ p hp, cochainValue k ⊤ v p hp = signValue k p := fun p hp =>
    congrFun (L.apply_symm_apply _) _
  have hvτ : (((cochainPresheaf k point).map (sqrtDeck fun _ => 1).op).f 0).app (op ⊤) v = -v :=
    cochain_ext_value k _ _ fun p hp => by
      rw [cochainValue_map, hv, signValue_deck, ← neg_one_smul k v, cochainValue_smul, hv,
        neg_one_mul]
  let s : (((restrictedSheafify k (𝟙 point)).obj (cochainsIn k q 0)).presheaf.obj
      (op ((Opens.map (𝟙 point)).obj ⊤))) := sheafifiedSection k (𝟙 point) (cochainsIn k q 0) ⊤ v
  let τ : q ⟶ q := sqrtDeck fun _ => 1
  have hs : ((globalComplex k point).map (𝟙 (K.obj (op q)) + K.map τ.op)).f 0 s = 0 := by
    refine Eq.trans (ConcreteCategory.congr_hom ((congrArg (globalSections k point).map
      (HomologicalComplex.add_f_apply (𝟙 (K.obj (op q))) (K.map τ.op) 0)).trans
        ((globalSections k point).map_add)) s) ?_
    refine (congrArg₂ (fun (a b : ((globalComplex k point).obj (K.obj (op q))).X 0) => a + b)
      (ConcreteCategory.congr_hom ((globalSections k point).map_id ((K.obj (op q)).X 0)) s)
      ?_).trans (add_neg_cancel _)
    exact (map_sheafifiedSection (k := k) (i := 𝟙 point) (((cochainPresheaf k point).map τ.op).f 0)
      ⊤ v).trans ((congrArg (sheafifiedSection k (𝟙 point) (cochainsIn k q 0) ⊤) hvτ).trans
        (map_neg _ v))
  obtain ⟨y, hy, -⟩ := exists_kernel_cycle k (𝟙 (K.obj (op q)) + K.map τ.op) 0 0 s hs
    (by rw [HomologicalComplex.shape _ _ _ (by simp)]; rfl)
  let κ := kernel.ι (𝟙 (K.obj (op q)) + K.map τ.op)
  let st := moduleStalk k x
  let b : st.obj ((oddPart K q τ).X 0) :=
    ((oddPart K q τ).X 0).presheaf.germ ⊤ x trivial y
  let g : st.obj ((restrictedSheafify k (𝟙 point)).obj (cochainsIn k q 0)) :=
    ((restrictedSheafify k (𝟙 point)).obj (cochainsIn k q 0)).presheaf.germ
      ((Opens.map (𝟙 point)).obj ⊤) x trivial s
  have hb : st.map (κ.f 0) b = g :=
    (TopCat.Presheaf.stalkFunctor_map_germ_apply _ x _ _ y).trans (congrArg _ hy)
  have hg : g ≠ 0 := fun h0 => by
    obtain ⟨W, hW, hmem, hz⟩ := (germ_sheafifiedSection_eq_zero_iff (k := k) (i := 𝟙 point)
      (cochainsIn k q 0) ⊤ trivial v).1 h0
    let p₀ : q.left := ⟨(PUnit.unit, (1 : ℂ)), one_pow 2⟩
    have h3 := congrArg (fun c => cochainValue k W c p₀ hmem) hz
    simp only [cochainValue_zero] at h3
    exact one_ne_zero (α := k) ((if_pos rfl).symm.trans ((hv p₀ trivial).symm.trans
      ((cochainValue_res k hW v p₀ hmem).symm.trans h3)))
  let φι : (oddPart K q τ).X 0 ⟶
      (twistedVanishingCycles k (U := point) (fun _ => 0) (fun _ => 1) (𝟙 point) 0).X 0 :=
    (CochainComplex.mappingCone.inl (twistedNearbyComparison k (U := point) (fun _ => 0)
      (fun _ => 1) (𝟙 point))).v (0 : ℤ) (0 + (0 - 1)) (by omega)
  let ψ : (twistedVanishingCycles k (U := point) (fun _ => 0) (fun _ => 1) (𝟙 point) 0).X 0 ⟶
      (oddPart K q τ).X 0 :=
    (CochainComplex.mappingCone.fst (twistedNearbyComparison k (U := point) (fun _ => 0)
      (fun _ => 1) (𝟙 point))).1.v (0 + (0 - 1)) (0 : ℤ) (by omega)
  have hψ : φι ≫ ψ = 𝟙 _ :=
    CochainComplex.mappingCone.inl_v_fst_v _ (0 : ℤ) (0 + (0 - 1)) (by omega)
  have hφ : ψ ≫ φι = 𝟙 _ := by
    have hL := isZero_oddPart_X k (U := point) (𝟙 point)
      (logSqrtCover (U := point) (fun _ => 0) fun _ => 1) (logSqrtDeck _ _)
      (show (0 : ℤ) + (0 - 1) < 0 by omega)
    refine CochainComplex.mappingCone.ext_from (twistedNearbyComparison k (U := point) (fun _ => 0)
      (fun _ => 1) (𝟙 point)) (0 : ℤ) (0 + (0 - 1)) (by omega) ?_ ?_
    · exact ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ φι) hψ).trans
        (Category.id_comp φι))).trans (Category.comp_id φι).symm
    · exact hL.eq_of_src _ _
  refine ⟨⟨st.map φι b, fun h0 => hg ?_⟩, fun a => ?_⟩
  · have hb0 : b = 0 := ((ConcreteCategory.congr_hom ((st.map_comp φι ψ).symm.trans
      ((congrArg st.map hψ).trans (st.map_id _))) b).symm).trans
        ((congrArg (st.map ψ) h0).trans (map_zero _))
    exact hb.symm.trans ((congrArg _ hb0).trans (map_zero _))
  · let b := st.map ψ a
    have hab : st.map φι b = a := (ConcreteCategory.congr_hom ((st.map_comp ψ φι).symm.trans
      ((congrArg st.map hφ).trans (st.map_id _))) a)
    rw [← hab]
    obtain ⟨W, hxW, v, hb⟩ := exists_germ_sheafifiedSection_eq (k := k) (i := 𝟙 point)
      (cochainsIn k q 0) x (st.map (κ.f 0) b)
    obtain rfl : W = ⊤ := top_le_iff.1 fun y _ => (Subsingleton.elim x y) ▸ hxW
    let s := sheafifiedSection k (𝟙 point) (cochainsIn k q 0) ⊤ v
    have hfix : st.map ((sqrtBaseChange k (U := point) (U' := point) (i := 𝟙 point)
        (i' := 𝟙 point) (j := 𝟙 point) (G := 𝟙 point) rfl (φ := fun _ => 1) (φ' := fun _ => 1)
        (fun _ => rfl)).f 0) (pullbackStalkHom (𝟙 point) _ x b) = b := by
      have hinj : Function.Injective (st.map (κ.f 0)) := by
        have : Mono (κ.f 0) := (HomologicalComplex.eval _ _ 0).map_mono κ
        exact (ModuleCat.mono_iff_injective _).1 (st.map_mono (κ.f 0))
      apply hinj
      refine (ConcreteCategory.congr_hom (stalk_sqrtBaseChange k (U := point) (U' := point)
        (i := 𝟙 point) (i' := 𝟙 point) (j := 𝟙 point) (G := 𝟙 point) rfl (φ := fun _ => 1)
        (φ' := fun _ => 1) (fun _ => rfl) x) b).trans ?_
      refine Eq.trans ?_ hb
      refine (congrArg (fun z => st.map _ (pullbackStalkHom (𝟙 point) _ x (st.map _ z))) hb.symm).trans ?_
      let w : (cochainsIn k q 0).obj (op ((Opens.map (𝟙 point)).obj ⊤)) :=
        (((cochainPresheaf k point).map (sqrtCoverMap (𝟙 point) (φ := fun _ => 1)
          (φ' := fun _ => 1) fun _ => rfl).op).f 0).app (op ⊤) v
      have hw : w = v := by
        refine cochain_ext_value k _ _ fun p hp => ?_
        unfold cochainValue
        exact congrFun (cochainFunctorXEquiv_map k
          (((preimageSpaces point).map (sqrtCoverMap (𝟙 point) (φ := fun _ => 1)
            (φ' := fun _ => 1) fun _ => rfl)).app ⊤).hom 0 v) _
      refine Eq.trans ?_ ((ConcreteCategory.congr_hom (sheafifiedGerm_square k (i := 𝟙 point)
        (i' := 𝟙 point) (j := 𝟙 point) (G := 𝟙 point) rfl ⊤ (x := x) trivial trivial
        (cochainsIn k q 0)) w).trans
          (congrArg ((sheafifiedGerm (k := k) (𝟙 point) ⊤ (x := x) trivial).app _) hw))
      refine congrArg (fun z => st.map _ (pullbackStalkHom (𝟙 point) _ x z)) ?_
      refine (TopCat.Presheaf.stalkFunctor_map_germ_apply _ x _ _ s).trans ?_
      exact congrArg _ (map_sheafifiedSection (k := k) (i := 𝟙 point)
        (((cochainPresheaf k point).map (sqrtCoverMap (𝟙 point) (φ := fun _ => 1)
          (φ' := fun _ => 1) fun _ => rfl).op).f 0) ⊤ v)
    exact stalk_fixed_of_comm k (𝟙 point) φι
      ((twistedVanishingCyclesPullback k (U := point) (U' := point) (i := 𝟙 point)
        (i' := 𝟙 point) (j := 𝟙 point) (G := 𝟙 point) rfl (f := fun _ => 0) (f' := fun _ => 0)
        (φ := fun _ => 1) (φ' := fun _ => 1) (fun _ => rfl) (fun _ => rfl) 0).f 0)
      ((sqrtBaseChange k (U := point) (U' := point) (i := 𝟙 point) (i' := 𝟙 point) (j := 𝟙 point)
        (G := 𝟙 point) rfl (φ := fun _ => 1) (φ' := fun _ => 1) (fun _ => rfl)).f 0)
      (inl_pullback_f k rfl (fun _ => rfl) (fun _ => rfl)) x hfix

end Circle

/-- **Morse points and clean critical sets**: for `f = y₁² + ⋯ + yₘ²` on `ℂˡ × ℂᵐ` the stalks
along `y = 0` have rank one in degree `-l`. -/
theorem finrank_stalk_clean (k : Type) [Field k] (l m : ℕ) (x : Fin l → ℂ) (j : ℤ) :
    Module.finrank k ((moduleStalk k x).obj ((twistedVanishingCycles k (sumSquares l m)
      (fun _ => 1) (squaresAxis l m) ((l : ℤ) + m)).homology j)) = if j = -(l : ℤ) then 1 else 0 :=
  finrank_stalk_sumSquares k x j

/-- **The twist survives where the function does not vanish identically**: along the punctured
line `y = 0` the classes of `y ^ 2` twisted by the coordinate of the line are a local system with
monodromy `-1`, so no global section is non-zero. -/
theorem twisted_line_no_global_section (k : Type) [Field k] (h2 : (2 : k) ≠ 0)
    (t : ((twistedVanishingCycles k (sumSquares 1 1) lineCoordinate puncturedLineIncl
      2).homology (-1)).presheaf.obj (op ⊤)) : t = 0 :=
  twistedLine_section_eq_zero k h2 t

/-- With constant twist the classes of `y ^ 2` along the punctured line have a global section. -/
theorem untwisted_line_global_section (k : Type) [Field k] :
    ∃ t : ((twistedVanishingCycles k (sumSquares 1 1) (fun _ => 1) puncturedLineIncl
      2).homology (-1)).presheaf.obj (op ⊤), t ≠ 0 :=
  exists_untwistedLine_section_ne_zero k

/-- **Functoriality: the identity acts as the identity**, in every degree, for every shift and
every function and twist: pull-back carries no sign of the dimension and no monodromy. -/
theorem twistedVanishingCyclesPullback_identity (k : Type) [Field k] {U P : TopCat.{0}}
    (f φ : U → ℂ) (i : P ⟶ U) (n p : ℤ) (x : P)
    (a : (moduleStalk k x).obj ((twistedVanishingCycles k f φ i n).X p)) :
    (moduleStalk k x).map ((twistedVanishingCyclesPullback k (i := i) (i' := i) (j := 𝟙 P)
        (G := 𝟙 U) ((Category.id_comp i).trans (Category.comp_id i).symm) (f := f) (φ := φ)
        (f' := f) (φ' := φ) (fun _ => rfl) (fun _ => rfl) n).f p)
      (pullbackStalkHom (𝟙 P) _ x a) = a :=
  stalk_twistedVanishingCyclesPullback_id k f φ i n p x a

end FarTopology.SkeinFloer.VanishingCyclesTest

end
