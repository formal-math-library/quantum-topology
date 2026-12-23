import Canon.Topology.Sheaves.LSpace
import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackFree
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Separation.Profinite
import Mathlib.Analysis.Normed.Group.Ultra
import Mathlib.NumberTheory.Padics.ProperSpace

universe u v

open CategoryTheory Opposite TopologicalSpace Topology Pointwise

/-- A discrete (e.g. finite discrete) space is an l-space.
Catalogue: nt-def-l-space-locally-compact-totally-disconnected-hausdorff-space. -/
theorem isLSpace_of_discreteTopology (X : Type u) [TopologicalSpace X] [DiscreteTopology X] :
    IsLSpace X where
  t2Space := inferInstance
  isTopologicalBasis := isTopologicalBasis_of_isOpen_of_nhds (fun _ h => h.2) fun a _ ha _ =>
    ⟨{a}, ⟨isCompact_singleton, isOpen_discrete _⟩, rfl, Set.singleton_subset_iff.2 ha⟩

/-- The real line is not an l-space: it has no nonempty compact open subset.
Catalogue: nt-def-l-space-locally-compact-totally-disconnected-hausdorff-space. -/
theorem not_isLSpace_real : ¬ IsLSpace ℝ := by
  intro h
  obtain ⟨V, ⟨hVc, hVo⟩, h0, -⟩ :=
    h.isTopologicalBasis.exists_subset_of_mem_open (Set.mem_univ (0 : ℝ)) isOpen_univ
  rcases isClopen_iff.1 ⟨hVc.isClosed, hVo⟩ with rfl | rfl
  · exact h0
  · exact not_bddAbove_univ hVc.bddAbove

/-- A locally compact, totally disconnected Hausdorff space is an l-space.
Catalogue: nt-def-l-space-locally-compact-totally-disconnected-hausdorff-space. -/
theorem isLSpace_of_locallyCompact_totallyDisconnected (X : Type u) [TopologicalSpace X]
    [T2Space X] [LocallyCompactSpace X] [TotallyDisconnectedSpace X] : IsLSpace X where
  t2Space := inferInstance
  isTopologicalBasis := by
    refine isTopologicalBasis_of_isOpen_of_nhds (fun _ h => h.2) fun x U hx hU => ?_
    obtain ⟨K, hK, hxK, hKU⟩ := exists_compact_subset hU hx
    obtain ⟨V, hV, hxV, hVK⟩ :=
      loc_compact_Haus_tot_disc_of_zero_dim.exists_subset_of_mem_open hxK isOpen_interior
    exact ⟨V, ⟨hK.of_isClosed_subset hV.1 (hVK.trans interior_subset), hV.2⟩, hxV,
      (hVK.trans interior_subset).trans hKU⟩

/-- A terminal abelian group has at most one element. -/
theorem subsingleton_of_isTerminal_ab {T : Ab.{u}} (h : Limits.IsTerminal T) : Subsingleton T := by
  have h0 : ∀ a : T, a = 0 := fun a =>
    congrArg (fun φ : T ⟶ T => φ.hom a) (h.hom_ext (𝟙 T) 0)
  exact ⟨fun a b => (h0 a).trans (h0 b).symm⟩

/-- On the empty space every l-sheaf has zero global sections (the sheaf condition for the empty
cover). Catalogue: nt-def-l-sheaf-sheaf-of-modules-over-the-locally-constant-function. -/
theorem LSheaf.subsingleton_sections_of_isEmpty {X : TopCat.{u}} [IsEmpty X] (F : LSheaf X) :
    Subsingleton F.sections :=
  subsingleton_of_isTerminal_ab (TopCat.Sheaf.isTerminalOfEqEmpty
    (⟨F.val.presheaf, F.isSheaf⟩ : TopCat.Sheaf Ab.{u} X)
    (Opens.ext (by ext x; exact isEmptyElim x) : (⊤ : Opens X) = ⊥))

/-- On a compact space every global section is compactly supported.
Catalogue: nt-not-sections-and-compactly-supported-sections-of-an-l-sheaf. -/
theorem LSheaf.compactSections_eq_top {X : TopCat.{u}} [CompactSpace X] (F : LSheaf X) :
    F.compactSections = ⊤ := by
  refine eq_top_iff.2 fun s _ => ⟨Set.univ, isClosed_univ, isCompact_univ, ?_⟩
  have hsub := subsingleton_of_isTerminal_ab (TopCat.Sheaf.isTerminalOfEqEmpty
    (⟨F.val.presheaf, F.isSheaf⟩ : TopCat.Sheaf Ab.{u} X)
    (Opens.ext (by ext x; simp) : (⟨Set.univᶜ, isClosed_univ.isOpen_compl⟩ : Opens X) = ⊥))
  exact @Subsingleton.elim _ hsub _ _

/-- The section `1` of the structure sheaf `C^∞` of `ℝ` is not compactly supported.
Catalogue: nt-not-sections-and-compactly-supported-sections-of-an-l-sheaf. -/
theorem LSheaf.one_notMem_compactSections_real :
    (1 : (locallyConstantSheaf (TopCat.of ℝ)).obj.obj (op ⊤)) ∉
      LSheaf.compactSections (SheafOfModules.unit (locallyConstantSheaf (TopCat.of ℝ))) := by
  rintro ⟨K, hK, hKc, h⟩
  obtain ⟨x, hx⟩ : ∃ x, x ∉ K := by
    by_contra! hall
    exact not_bddAbove_univ (hKc.bddAbove.mono fun x _ => hall x)
  have h' : (1 : LocallyConstant ↥(⟨Kᶜ, hK.isOpen_compl⟩ : Opens (TopCat.of ℝ)) ℂ) = 0 :=
    (PresheafOfModules.unit_map_one _ _).symm.trans h
  exact one_ne_zero (show (1 : ℂ) = 0 from DFunLike.congr_fun h' ⟨x, hx⟩)

/-- The germ of the constant section `1` of `C^∞` is nonzero at every point.
Catalogue: nt-def-stalk-of-a-sheaf. -/
theorem LSheaf.germ_one_ne_zero {X : TopCat.{u}} (x : X) :
    TopCat.Presheaf.germ (SheafOfModules.unit (locallyConstantSheaf X)).val.presheaf ⊤ x trivial
      (1 : (locallyConstantSheaf X).obj.obj (op ⊤)) ≠ 0 := by
  intro h
  obtain ⟨W, hxW, iU, iV, e⟩ := TopCat.Presheaf.germ_eq (U := ⊤) (V := ⊤) _ x trivial trivial _ _
    (h.trans (map_zero _).symm)
  have e' := congrArg (fun φ : (SheafOfModules.unit (locallyConstantSheaf X)).val.presheaf.obj
    (op W) => (show LocallyConstant ↥W ℂ from φ) ⟨x, hxW⟩) e
  exact one_ne_zero (show (1 : ℂ) = 0 from e')

/-- A section vanishing on a neighbourhood of `x` has zero germ at `x`.
Catalogue: nt-def-stalk-of-a-sheaf. -/
theorem LSheaf.germ_eq_zero_of_res_eq_zero {X : TopCat.{u}} (F : LSheaf X) {U W : Opens X}
    (hWU : W ≤ U) {x : X} (hxW : x ∈ W) (s : F.val.presheaf.obj (op U))
    (hs : F.val.presheaf.map (homOfLE hWU).op s = 0) :
    TopCat.Presheaf.germ F.val.presheaf U x (hWU hxW) s = 0 := by
  rw [← TopCat.Presheaf.germ_res_apply F.val.presheaf (homOfLE hWU) x hxW s, hs, map_zero]

/-- The preimage functor `Opens X ⥤ Opens Y` of a continuous map is final (helper: `⊤` is
terminal in every comma category). -/
theorem TopologicalSpace.Opens.map_final {X Y : TopCat.{u}} (q : Y ⟶ X) : (Opens.map q).Final :=
  ⟨fun V => isConnected_of_isTerminal _
    (Limits.IsTerminal.ofUniqueHom (Y := StructuredArrow.mk
      (homOfLE le_top : V ⟶ (Opens.map q).obj ⊤))
      (fun _ => StructuredArrow.homMk (homOfLE le_top))
      fun _ _ => StructuredArrow.hom_ext _ _ (Subsingleton.elim _ _))⟩

/-- The pullback of the structure sheaf `C^∞_X` is the structure sheaf `C^∞_Y`.
Catalogue: nt-con-pullback-and-restriction-of-l-sheaves. -/
theorem LSheaf.nonempty_pullbackObjUnitIso {X Y : TopCat.{u}} (q : Y ⟶ X) :
    Nonempty ((LSheaf.pullback q).obj (SheafOfModules.unit (locallyConstantSheaf X)) ≅
      SheafOfModules.unit (locallyConstantSheaf Y)) := by
  have := Opens.map_final q
  have : (PresheafOfModules.pushforward.{u} (LSheaf.locallyConstantComap q).hom).IsRightAdjoint :=
    Functor.isRightAdjoint_of_leftAdjointObjIsDefined_eq_top
      (PresheafOfModules.pullbackObjIsDefined_eq_top (F := Opens.map q)
        (R := (locallyConstantSheaf Y).obj) (LSheaf.locallyConstantComap q).hom)
  unfold LSheaf.pullback
  exact ⟨asIso (SheafOfModules.pullbackObjUnitToUnit _)⟩

/-- The pullback along the identity of `X` is the identity functor of `Sh(X)`.
Catalogue: nt-con-pullback-and-restriction-of-l-sheaves. -/
theorem LSheaf.nonempty_pullbackIdIso (X : TopCat.{u}) :
    Nonempty (LSheaf.pullback (𝟙 X) ≅ 𝟭 (LSheaf X)) := by
  unfold LSheaf.pullback
  exact ⟨SheafOfModules.pullbackId _⟩

/-- Each action map `F(U) → F(g⁻¹U)` of a G-sheaf is injective (it has the inverse `g⁻¹`).
Catalogue: nt-def-g-sheaves-on-an-l-space-and-the-functors-sec-res. -/
theorem GSheaf.act_injective {G : Type u} [Group G] [TopologicalSpace G] {X : TopCat.{u}}
    [MulAction G X] [ContinuousSMul G X] (F : GSheaf G X) (g : G) (U : Opens X) :
    Function.Injective (F.act g U) := by
  intro s t hst
  have h3 : F.act (g * g⁻¹) U s = F.act (g * g⁻¹) U t := by
    rw [F.act_mul, F.act_mul, hst]
  have key : ∀ k : G, k = 1 → F.act k U s = F.act k U t → s = t := by
    rintro k rfl h
    rw [F.act_one, F.act_one] at h
    exact ((forget Ab).mapIso (F.sheaf.val.presheaf.mapIso (eqToIso (congrArg op (Opens.ext
      (by ext; simp [Opens.smulPreimage]) : U = U.smulPreimage (1 : G)))))).toEquiv.injective h
  exact key _ (mul_inv_cancel g) h3

/-- For a discrete group `G`, the structure sheaf `C^∞` with translation `f ↦ f(g • ·)` is a
G-sheaf (smoothness holds with the open subgroup `⊥`).
Catalogue: nt-def-g-sheaves-on-an-l-space-and-the-functors-sec-res. -/
theorem GSheaf.exists_sheaf_eq_unit {G : Type v} [Group G] [TopologicalSpace G]
    [DiscreteTopology G] {X : TopCat.{u}} [MulAction G X] [ContinuousSMul G X] :
    ∃ F : GSheaf G X, F.sheaf = SheafOfModules.unit (locallyConstantSheaf X) :=
  ⟨{ sheaf := SheafOfModules.unit (locallyConstantSheaf X)
     act g U := (locallyConstantTranslate g U).toAddMonoidHom
     act_smul g U f s := map_mul (locallyConstantTranslate g U) f s
     act_res _ _ _ _ _ := LocallyConstant.ext fun _ => rfl
     act_one U s := LocallyConstant.ext fun x =>
       DFunLike.congr_arg (show LocallyConstant U ℂ from s) (Subtype.ext (one_smul G x.1))
     act_mul g h U s := LocallyConstant.ext fun x =>
       DFunLike.congr_arg (show LocallyConstant U ℂ from s) (Subtype.ext (mul_smul g h x.1))
     smooth s _ := ⟨⊥, isOpen_discrete _, fun k hk => by
       rw [Subgroup.mem_bot] at hk
       subst hk
       exact LocallyConstant.ext fun x =>
         DFunLike.congr_arg (show LocallyConstant (⊤ : Opens X) ℂ from s)
           (Subtype.ext (one_smul G x.1))⟩ }, rfl⟩

/-- For `P = ⊥` in an infinite discrete group, the constant function `1` is not in `i(ℂ)`: its
support is not compact modulo `P`.
Catalogue: nt-def-compact-induction. -/
theorem Subgroup.const_notMem_inducedSpace_bot {G : Type u} [Group G] [TopologicalSpace G]
    [DiscreteTopology G] [Infinite G] :
    (fun _ => (1 : ℂ)) ∉
      (⊥ : Subgroup G).inducedSpace (Representation.trivial ℂ (⊥ : Subgroup G) ℂ) := by
  rintro ⟨-, -, C, hC, hsupp⟩
  have hu : (Set.univ : Set G) ⊆ C := fun g _ => by
    obtain ⟨p, hp, c, hc, rfl⟩ := hsupp (show g ∈ Function.support fun _ : G => (1 : ℂ) by simp)
    rw [SetLike.mem_coe, Subgroup.mem_bot] at hp
    simpa [hp] using hc
  exact Set.infinite_univ (hC.finite_of_discrete.subset hu)

/-- For `P = G` discrete, every orbit map `g ↦ σ(g) v` lies in `i(L)` (support compact modulo
`P` although not compact). Catalogue:
nt-def-compact-induction. -/
theorem Subgroup.orbitMap_mem_inducedSpace_top {G : Type u} [Group G] [TopologicalSpace G]
    [DiscreteTopology G] {L : Type u} [AddCommGroup L] [Module ℂ L]
    (σ : Representation ℂ (⊤ : Subgroup G) L) (v : L) :
    (fun g => σ ⟨g, Subgroup.mem_top g⟩ v) ∈ (⊤ : Subgroup G).inducedSpace σ := by
  refine ⟨fun p g => ?_, ⟨⊥, isOpen_discrete _, fun g k hk => ?_⟩, {1}, isCompact_singleton,
    fun g _ => ⟨g, Subgroup.mem_top g, 1, rfl, mul_one g⟩⟩
  · rw [← Module.End.mul_apply, ← map_mul]
    rfl
  · rw [Subgroup.mem_bot] at hk
    subst hk
    simp only [mul_one]

/-- `res_Z` is defined for every subset `Z` (in particular closed points, as in `F({x})`), and it
sends the structure sheaf `C^∞_X` to `C^∞_Z`. Catches a `res` restricted to open subsets.
Catalogue: nt-con-pullback-and-restriction-of-l-sheaves. -/
theorem LSheaf.nonempty_resObjUnitIso {X : TopCat.{u}} (Z : Set X) :
    Nonempty ((LSheaf.res Z).obj (SheafOfModules.unit (locallyConstantSheaf X)) ≅
      SheafOfModules.unit (locallyConstantSheaf (TopCat.of Z))) :=
  LSheaf.nonempty_pullbackObjUnitIso (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩)

/-- The fibre `(C^∞)_x` is defined at every point `x` and the germ of `1` in it is nonzero.
Catches a `stalk` defined only at isolated points. Catalogue: nt-def-stalk-of-a-sheaf. -/
theorem LSheaf.stalk_unit_germ_one_ne_zero {X : TopCat.{u}} (x : X) :
    (TopCat.Presheaf.germ (SheafOfModules.unit (locallyConstantSheaf X)).val.presheaf ⊤ x trivial
      (1 : (locallyConstantSheaf X).obj.obj (op ⊤)) :
        LSheaf.stalk (SheafOfModules.unit (locallyConstantSheaf X)) x) ≠ 0 :=
  LSheaf.germ_one_ne_zero x

/-- Smoothness of a G-sheaf is asked of compactly supported sections `s ∈ F_c(X)`: for each such
`s` it supplies an open subgroup. Catches a `GSheaf` whose smoothness axiom drops the
compact-support hypothesis. Catalogue: nt-def-g-sheaves-on-an-l-space-and-the-functors-sec-res. -/
theorem GSheaf.isOpen_smooth_choose {G : Type v} [Group G] [TopologicalSpace G] {X : TopCat.{u}}
    [MulAction G X] [ContinuousSMul G X] (F : GSheaf G X) (s : F.sheaf.sections)
    (hs : s ∈ F.sheaf.compactSections) : IsOpen ((F.smooth s hs).choose : Set G) :=
  (F.smooth s hs).choose_spec.1

noncomputable section

namespace LSpacePrepWitness

/-- The additive group of `ℤ_[2]`, written multiplicatively. -/
abbrev G₂ : Type := Multiplicative ℤ_[2]

/-- The l-space `ℤ_[2]` as a topological space. -/
abbrev X₂ : TopCat.{0} := TopCat.of ℤ_[2]

/-- `ℤ_[2]` acts on itself by translation `g • x = g + x`. -/
instance : MulAction G₂ X₂ := inferInstanceAs (MulAction (Multiplicative ℤ_[2]) ℤ_[2])

instance : ContinuousSMul G₂ X₂ :=
  ⟨(continuous_toAdd.comp continuous_fst).add
    (continuous_snd : Continuous fun p : G₂ × ℤ_[2] => p.2)⟩

/-- The open subgroup of translations by elements of norm `< δ` (ultrametric inequality). -/
def ballSubgroup {δ : ℝ} (hδ : 0 < δ) : Subgroup G₂ where
  carrier := {k | ‖Multiplicative.toAdd k‖ < δ}
  one_mem' := by simpa using hδ
  mul_mem' {a b} ha hb := by
    change ‖Multiplicative.toAdd a‖ < δ at ha
    change ‖Multiplicative.toAdd b‖ < δ at hb
    change ‖Multiplicative.toAdd a + Multiplicative.toAdd b‖ < δ
    exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ha hb)
  inv_mem' {a} ha := by simpa using ha

theorem isOpen_ballSubgroup {δ : ℝ} (hδ : 0 < δ) : IsOpen (ballSubgroup hδ : Set G₂) :=
  isOpen_lt (continuous_norm.comp continuous_toAdd) continuous_const

/-- A locally constant function on `ℤ_[2]` is uniformly locally constant. -/
theorem exists_uniform (s : LocallyConstant (⊤ : Opens X₂) ℂ) :
    ∃ δ > 0, ∀ y y' : (⊤ : Opens X₂), dist (y.1 : ℤ_[2]) y'.1 < δ → s y = s y' := by
  let f : ℤ_[2] → ℂ := fun x => s ⟨x, trivial⟩
  have hf : IsLocallyConstant f :=
    s.isLocallyConstant.comp_continuous (continuous_id.subtype_mk _)
  obtain ⟨δ, hδ, hball⟩ := lebesgue_number_lemma_of_metric (c := fun z : ℂ => f ⁻¹' {z})
    (isCompact_univ (X := ℤ_[2])) (fun z => hf.isOpen_fiber z)
    (fun x _ => Set.mem_iUnion.2 ⟨f x, rfl⟩)
  refine ⟨δ, hδ, fun y y' hyy' => ?_⟩
  obtain ⟨z, hz⟩ := hball y'.1 trivial
  have h1 : f y.1 = z := hz hyy'
  have h2 : f y'.1 = z := hz (Metric.mem_ball_self hδ)
  exact h1.trans h2.symm

/-- The structure sheaf `C^∞` of `ℤ_[2]` with the translation action `(g • f)(x) = f(g + x)` of
the non-discrete l-group `ℤ_[2]`: a G-sheaf whose smoothness is a genuine condition (Lebesgue
number lemma). Catalogue: nt-def-g-sheaves-on-an-l-space-and-the-functors-sec-res. -/
def translationGSheaf_prepWitness : GSheaf G₂ X₂ where
  sheaf := SheafOfModules.unit (locallyConstantSheaf X₂)
  act g U := (locallyConstantTranslate g U).toAddMonoidHom
  act_smul g U f s := map_mul (locallyConstantTranslate g U) f s
  act_res _ _ _ _ _ := LocallyConstant.ext fun _ => rfl
  act_one U s := LocallyConstant.ext fun x =>
    DFunLike.congr_arg (show LocallyConstant U ℂ from s) (Subtype.ext (one_smul G₂ x.1))
  act_mul g h U s := LocallyConstant.ext fun x =>
    DFunLike.congr_arg (show LocallyConstant U ℂ from s) (Subtype.ext (mul_smul g h x.1))
  smooth s _ := by
    obtain ⟨δ, hδ, hs⟩ := exists_uniform (show LocallyConstant (⊤ : Opens X₂) ℂ from s)
    refine ⟨ballSubgroup hδ, isOpen_ballSubgroup hδ, fun k hk =>
      LocallyConstant.ext fun x => ?_⟩
    refine hs ⟨k • x.1, trivial⟩ ⟨x.1, trivial⟩ ?_
    change dist (Multiplicative.toAdd k + (x.1 : ℤ_[2])) x.1 < δ
    change ‖Multiplicative.toAdd k‖ < δ at hk
    simpa [dist_eq_norm] using hk

/-- Multiplication by `2` (`𝟙 + 𝟙`), a G-equivariant endomorphism of
`translationGSheaf_prepWitness` that is neither zero nor the identity.
Catalogue: nt-def-g-sheaves-on-an-l-space-and-the-functors-sec-res. -/
def twoHom_prepWitness :
    GSheaf.Hom translationGSheaf_prepWitness translationGSheaf_prepWitness where
  hom := 𝟙 _ + 𝟙 _
  comm g U s := by
    change (translationGSheaf_prepWitness.act g U s) +
      (translationGSheaf_prepWitness.act g U s) = translationGSheaf_prepWitness.act g U (s + s)
    rw [map_add]

end LSpacePrepWitness

end

