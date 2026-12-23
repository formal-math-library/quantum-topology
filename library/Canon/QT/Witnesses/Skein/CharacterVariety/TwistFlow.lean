import Canon.Skein.CharacterVariety.TwistFlow
import Canon.Skein.CharacterVariety.TwistFlow.Sanity
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Topology.Homotopy.Lifting

open CategoryTheory Topology Set

universe u
open scoped Manifold

noncomputable section

local notation "E²" => EuclideanSpace ℝ (Fin 2)
local notation "SU₂" => Matrix.specialUnitaryGroup (Fin 2) ℂ

namespace QT.Witnesses.Skein.CharacterVariety.TwistFlow

open _root_.Skein _root_.Skein.TwistFlowCut

/-- The punctured plane `ℝ² ∖ {0}`. -/
def punctured : TopologicalSpace.Opens E² := ⟨{0}ᶜ, isOpen_compl_singleton⟩

/-- `ℂ* ≃ ℝ² ∖ {0}`. -/
def puncturedHomeo : {z : ℂ // z ≠ 0} ≃ₜ punctured :=
  eP.toHomeomorph.subtype fun z => by
    show z ≠ 0 ↔ eP z ≠ 0
    rw [Ne, Ne, LinearIsometryEquiv.map_eq_zero_iff]

/-- `exp : ℂ → ℝ² ∖ {0}` is a covering with deck group `2πiℤ`. -/
theorem isAddQuotientCoveringMap_expPunctured :
    IsAddQuotientCoveringMap
      (puncturedHomeo ∘ fun z : ℂ ↦ (⟨_, z.exp_ne_zero⟩ : {z : ℂ // z ≠ 0}))
      (AddSubgroup.zmultiples (2 * Real.pi * Complex.I)) :=
  Complex.isAddQuotientCoveringMap_exp.homeomorph_comp _

/-- The fundamental group of the punctured plane is abelian. -/
theorem fundamentalGroup_comm (x : punctured) (a b : FundamentalGroup punctured x) :
    a * b = b * a := by
  have hp := isAddQuotientCoveringMap_expPunctured.toMultiplicative
  obtain ⟨e, he⟩ := hp.surjective x
  let e' : _ ⁻¹' {x} := ⟨e, he⟩
  apply (hp.fundamentalGroupEquiv e').injective
  simp only [map_mul]
  exact mul_comm _ _

/-- An element `g` of `G` as an isomorphism of `SingleObj G`. -/
def isoOf {G : Type*} [Group G] {a b : SingleObj G} (g : G) : a ≅ b where
  hom := g
  inv := g⁻¹
  hom_inv_id := by rw [SingleObj.comp_as_mul, inv_mul_cancel]; rfl
  inv_hom_id := by rw [SingleObj.comp_as_mul, mul_inv_cancel]; rfl

/-- A morphism of `SingleObj G` as an element of `G`. -/
abbrev homVal {G : Type*} [Group G] {a b : SingleObj G} (f : a ⟶ b) : G := f

theorem conj_aux {G : Type*} [Group G] (a b m r : G)
    (h : r * (a⁻¹ * m * b) = a⁻¹ * m * b * r) : a * r * a⁻¹ * m = m * (b * r * b⁻¹) :=
  calc a * r * a⁻¹ * m = a * (r * (a⁻¹ * m * b)) * b⁻¹ := by group
    _ = a * (a⁻¹ * m * b * r) * b⁻¹ := by rw [h]
    _ = m * (b * r * b⁻¹) := by group

/-- On a path-connected space, an element `r` commuting with the holonomy of every loop at `x₀`
extends to an automorphism of the flat bundle `E` with value `r` at `x₀` (transport `r` along
paths from `x₀`). -/
theorem exists_aut {X : Type*} [TopologicalSpace X] [PathConnectedSpace X] {G : Type*} [Group G]
    (E : FundamentalGroupoid X ⥤ SingleObj G) (x₀ : X) (r : G)
    (hr : ∀ ℓ : FundamentalGroupoid.mk x₀ ⟶ FundamentalGroupoid.mk x₀,
      r * homVal (E.map ℓ) = homVal (E.map ℓ) * r) :
    ∃ α : E ≅ E, (α.hom.app (FundamentalGroupoid.mk x₀) : G) = r := by
  let γ : ∀ c : FundamentalGroupoid X, FundamentalGroupoid.mk x₀ ⟶ c := fun c =>
    Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath x₀ c.as)
  let e : FundamentalGroupoid X → G := fun c => E.map (γ c)
  have hinv : ∀ {c d : FundamentalGroupoid X} (f : c ⟶ d), (E.map (inv f) : G) = (E.map f)⁻¹ :=
    fun f => by rw [Functor.map_inv, SingleObj.inv_as_inv]
  refine ⟨NatIso.ofComponents (fun c => isoOf (e c * r * (e c)⁻¹)) ?_, ?_⟩
  · intro c d f
    show (e d * r * (e d)⁻¹) * (E.map f : G) = (E.map f : G) * (e c * r * (e c)⁻¹)
    have h := hr (γ c ≫ f ≫ inv (γ d))
    rw [E.map_comp, E.map_comp, SingleObj.comp_as_mul, SingleObj.comp_as_mul, hinv] at h
    exact conj_aux _ _ _ _ h
  · show e _ * r * (e _)⁻¹ = r
    have h := hr (γ (FundamentalGroupoid.mk x₀))
    rw [mul_inv_eq_iff_eq_mul]
    exact h.symm

/-- For `g ∈ SU(2)`, `g* = (tr g) − g` (`tr g = 2 Re g₀₀` real). -/
theorem star_su2 (g : SU₂) :
    star g.1 = ((2 * (g.1.trace.re / 2) : ℝ) : ℂ) • 1 - g.1 := by
  obtain ⟨hd, hc, -⟩ := su2_entries g
  have hT : ((2 * (g.1.trace.re / 2) : ℝ) : ℂ) = g.1 0 0 + (starRingEnd ℂ) (g.1 0 0) := by
    rw [mul_div_cancel₀ _ two_ne_zero, Matrix.trace_fin_two, hd, Complex.add_conj]
    apply Complex.ext <;> simp
  rw [hT]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.star_apply, hd, hc]

theorem star_twistRotation (g : SU₂) (t : ℝ) :
    star (twistRotation g.1 t) = twistRotation g.1 (-t) := by
  have hs := star_su2 g
  simp only [twistRotation, star_add, star_smul, star_sub, star_one, hs, Complex.star_def,
    Complex.conj_ofReal, mul_neg, Real.cos_neg, Real.sin_neg, neg_div, Complex.ofReal_neg]
  set τ : ℂ := ((g.1.trace.re / 2 : ℝ) : ℂ)
  have h2 : ((2 * (g.1.trace.re / 2) : ℝ) : ℂ) = 2 * τ := by push_cast [τ]; ring
  rw [h2]
  module

/-- The twist rotation `R_t` of a non-central `g ∈ SU(2)` is in `SU(2)`. -/
theorem twistRotation_mem (g : SU₂) (hg : g ∉ Subgroup.center SU₂) (t : ℝ) :
    twistRotation g.1 t ∈ SU₂ := by
  have hs := one_sub_sq_half_trace_pos g hg
  refine Matrix.mem_specialUnitaryGroup_iff.2 ⟨?_, ?_⟩
  · rw [Matrix.mem_unitaryGroup_iff', star_twistRotation]
    simpa using twistRotation_mul_neg g hs (-t)
  · obtain ⟨hd, hc, h00⟩ := su2_entries g
    set τ : ℝ := g.1.trace.re / 2 with hτ
    have hsum : g.1 0 0 + (starRingEnd ℂ) (g.1 0 0) = 2 * (τ : ℂ) := by
      rw [Complex.add_conj, hτ, Matrix.trace_fin_two, hd, Complex.add_conj]
      push_cast; simp
    set c := Real.cos (2 * Real.pi * t)
    set sn := Real.sin (2 * Real.pi * t)
    set k := sn / Real.sqrt (1 - τ ^ 2)
    have hk : k ^ 2 * (1 - τ ^ 2) = sn ^ 2 := by
      rw [div_pow, Real.sq_sqrt hs.le, div_mul_cancel₀ _ hs.ne']
    have hkC : (k : ℂ) ^ 2 * (1 - (τ : ℂ) ^ 2) = (sn : ℂ) ^ 2 := by exact_mod_cast hk
    have hcs : (c : ℂ) ^ 2 + (sn : ℂ) ^ 2 = 1 := by
      exact_mod_cast Real.cos_sq_add_sin_sq (2 * Real.pi * t)
    rw [Matrix.det_fin_two]
    simp only [twistRotation, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply,
      Matrix.one_apply_eq, Matrix.one_apply_ne (show (0 : Fin 2) ≠ 1 by decide),
      Matrix.one_apply_ne (show (1 : Fin 2) ≠ 0 by decide), hd, hc, smul_eq_mul, mul_one,
      mul_zero, zero_add, ← hτ]
    linear_combination hcs + (k : ℂ) ^ 2 * h00 + hkC + ((c : ℂ) * k - (k : ℂ) ^ 2 * τ) * hsum

/-- `R_t` as an element of `SU(2)`. -/
def rotSU (g : SU₂) (hg : g ∉ Subgroup.center SU₂) (t : ℝ) : SU₂ :=
  ⟨twistRotation g.1 t, twistRotation_mem g hg t⟩

/-- `R_t` commutes with everything commuting with `g` (it is a combination of `1` and `g`). -/
theorem twistRotation_comm (g h : Matrix (Fin 2) (Fin 2) ℂ) (hgh : g * h = h * g) (t : ℝ) :
    twistRotation g t * h = h * twistRotation g t := by
  simp only [twistRotation, add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, sub_mul,
    Matrix.mul_sub, one_mul, mul_one, hgh]

theorem isEmbedding_of_val {A B : Type*} [TopologicalSpace A] [TopologicalSpace B] {U : Set B}
    (f : A → U) (hf : IsEmbedding fun a => (f a : B)) : IsEmbedding f :=
  IsEmbedding.of_comp (continuous_induced_rng.2 hf.continuous) continuous_subtype_val hf

theorem isEmbedding_val_val {A : Type*} [TopologicalSpace A] {s : Set A} {t : Set s} :
    IsEmbedding fun y : t => (y : A) :=
  IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal

theorem isEmbedding_restrict_side {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    (p : C(A, B)) (V : Set A) (s : Set A) (hs : IsEmbedding fun y : s => p y) :
    IsEmbedding fun y : (Subtype.val ⁻¹' s : Set V) => p y.1.1 :=
  hs.comp (f := fun y : (Subtype.val ⁻¹' s : Set V) => (⟨y.1.1, y.2⟩ : s))
    (isEmbedding_of_val _ isEmbedding_val_val)

/-- The cut `σ` of `S` along `α` restricted over an open `U ⊆ S`: the open part `j⁻¹(U)` of `S|α`,
a cut of `U` along `α ∩ U`. -/
def restrictCut {S : Type u} [TopologicalSpace S] {α : Set S} (σ : SplitSurface S α)
    (U : TopologicalSpace.Opens S) (α' : Set U) (hα' : ∀ y : U, y ∈ α' ↔ (y : S) ∈ α) :
    SplitSurface U α' where
  carrier := (⟨σ.proj ⁻¹' U, U.isOpen.preimage σ.proj.continuous⟩ :
    TopologicalSpace.Opens σ.carrier)
  proj := ⟨fun y => ⟨σ.proj y.1, y.2⟩,
    continuous_induced_rng.2 (σ.proj.continuous.comp continuous_subtype_val)⟩
  isQuotientMap_proj := σ.isQuotientMap_proj.restrictPreimage_isOpen U.isOpen
  isEmbedding_interior := by
    refine isEmbedding_of_val _ ?_
    have hk : ∀ y : (𝓡∂ 2).interior (⟨σ.proj ⁻¹' U, U.isOpen.preimage σ.proj.continuous⟩ :
        TopologicalSpace.Opens σ.carrier), y.1.1 ∈ (𝓡∂ 2).interior σ.carrier := fun y =>
      (Set.ext_iff.1 ModelWithCorners.interior_open y.1).1 y.2
    exact σ.isEmbedding_interior.comp (f := fun y => ⟨y.1.1, hk y⟩)
      (isEmbedding_of_val _ isEmbedding_val_val)
  image_interior := by
    ext y
    rw [mem_compl_iff, hα', ← mem_compl_iff, ← Set.ext_iff.1 σ.image_interior,
      ModelWithCorners.interior_open]
    constructor
    · rintro ⟨x, hx, rfl⟩; exact ⟨x.1, hx, rfl⟩
    · rintro ⟨x, hx, hxy⟩
      exact ⟨⟨x, show σ.proj x ∈ U from hxy ▸ y.2⟩, hx, Subtype.ext hxy⟩
  plus := Subtype.val ⁻¹' σ.plus
  minus := Subtype.val ⁻¹' σ.minus
  disjoint_plus_minus := σ.disjoint_plus_minus.preimage _
  plus_union_minus := by
    rw [ModelWithCorners.boundary_open, ← σ.plus_union_minus, preimage_union]
  isEmbedding_plus := by
    refine isEmbedding_of_val _ ?_
    exact isEmbedding_restrict_side σ.proj _ σ.plus σ.isEmbedding_plus
  image_plus := by
    ext y
    rw [hα', ← Set.ext_iff.1 σ.image_plus]
    constructor
    · rintro ⟨x, hx, rfl⟩; exact ⟨x.1, hx, rfl⟩
    · rintro ⟨x, hx, hxy⟩
      exact ⟨⟨x, show σ.proj x ∈ U from hxy ▸ y.2⟩, hx, Subtype.ext hxy⟩
  isEmbedding_minus := by
    refine isEmbedding_of_val _ ?_
    exact isEmbedding_restrict_side σ.proj _ σ.minus σ.isEmbedding_minus
  image_minus := by
    ext y
    rw [hα', ← Set.ext_iff.1 σ.image_minus]
    constructor
    · rintro ⟨x, hx, rfl⟩; exact ⟨x.1, hx, rfl⟩
    · rintro ⟨x, hx, hxy⟩
      exact ⟨⟨x, show σ.proj x ∈ U from hxy ▸ y.2⟩, hx, Subtype.ext hxy⟩

attribute [local instance] finrank_real_complex_fact'

theorem unitCircle_ne_zero (z : Circle) : unitCircle z ≠ 0 := by
  show eP z ≠ 0
  rw [Ne, LinearIsometryEquiv.map_eq_zero_iff]; exact Circle.coe_ne_zero z

/-- The unit circle `C` as a closed curve of the punctured plane. -/
def circleP : ClosedCurve punctured :=
  ⟨fun z => ⟨unitCircle z, unitCircle_ne_zero z⟩,
    (ContMDiff.subtypeVal_comp_iff punctured _).1 unitCircle.contMDiff⟩

theorem mem_range_circleP (y : punctured) :
    y ∈ Set.range circleP ↔ (y : E²) ∈ Set.range unitCircle := by
  constructor
  · rintro ⟨z, rfl⟩; exact ⟨z, rfl⟩
  · rintro ⟨z, hz⟩; exact ⟨z, Subtype.ext hz⟩

/-- The punctured plane cut along the unit circle: the punctured closed disc and the closed
exterior. -/
def cutP : SplitSurface punctured (Set.range circleP) :=
  restrictCut cutSurface punctured _ mem_range_circleP

theorem isEmbedding_circleP : IsEmbedding circleP :=
  isEmbedding_of_val _ (eP.toHomeomorph.isEmbedding.comp IsEmbedding.subtypeVal)

instance : PathConnectedSpace punctured := by
  have h : IsPathConnected (({0} : Set E²)ᶜ) := isPathConnected_compl_singleton_of_one_lt_rank
    (by rw [← Module.finrank_eq_rank, finrank_euclideanSpace]; norm_num) 0
  exact isPathConnected_iff_pathConnectedSpace.1 h

/-- Which piece of the cut a point lies on: `false` on the punctured disc, `true` on the
exterior. -/
def side (y : cutP.carrier) : Bool := y.1.isRight

theorem continuous_side : Continuous side :=
  (continuous_sum_dom.2 ⟨continuous_const, continuous_const⟩).comp continuous_subtype_val

/-- A path of the cut surface stays on one piece. -/
theorem side_eq {c d : FundamentalGroupoid cutP.carrier} (f : c ⟶ d) : side c.as = side d.as := by
  obtain ⟨p, -⟩ := Quotient.exists_rep f
  have h := PreconnectedSpace.constant (α := unitInterval) inferInstance
    (continuous_side.comp p.continuous) (x := 0) (y := 1)
  simpa using h

/-- The loop `C` at `C(1)`. -/
def loopP :=
  FundamentalGroupoid.fromPath
    (Path.Homotopic.Quotient.mk (Canon.Skein.loopPath (circleP : C(Circle, punctured))))

/-- The holonomy of `E` around the unit circle, as an element of `SU(2)`. -/
def holP (E : FlatSU2Bundle punctured) : SU₂ := E.map loopP

/-- Every loop at `C(1)` has holonomy commuting with `R_t` of the holonomy around `C`. -/
theorem rot_comm (E : FlatSU2Bundle punctured) (hg : holP E ∉ Subgroup.center SU₂) (t : ℝ)
    (ℓ : FundamentalGroupoid.mk (circleP 1) ⟶ FundamentalGroupoid.mk (circleP 1)) :
    rotSU (holP E) hg t * homVal (E.map ℓ) = homVal (E.map ℓ) * rotSU (holP E) hg t := by
  apply Subtype.ext
  show twistRotation (holP E).1 t * (homVal (E.map ℓ)).1 =
    (homVal (E.map ℓ)).1 * twistRotation (holP E).1 t
  apply twistRotation_comm
  have h0 : loopP ≫ ℓ = ℓ ≫ loopP := fundamentalGroup_comm _ ℓ loopP
  have h1 : homVal (E.map loopP) * homVal (E.map ℓ) = homVal (E.map ℓ) * homVal (E.map loopP) := by
    have := congrArg (fun m => homVal (E.map m)) h0
    simpa only [Functor.map_comp, SingleObj.comp_as_mul] using this.symm
  exact congrArg Subtype.val h1

/-- If `[F] = [E]` with `E` in `M°_C`, then `F` is `E` reglued along the unit circle by `R_t`:
`π*F ≅ π*E` by `π*φ⁻¹` on the disc and `π*(α_t ∘ φ⁻¹)` on the exterior, `α_t` the automorphism
of `E` with value `R_t` at `C(1)`. -/
theorem isGoldmanTwist_of_eq (t : ℝ) (E F : FlatSU2Bundle punctured)
    (h : ⟦E⟧ ∈ nonCentralLocus circleP) (hEF : (⟦E⟧ : FlatSU2Moduli punctured) = ⟦F⟧) :
    IsGoldmanTwist circleP cutP t E F := by
  obtain ⟨φ⟩ := Quotient.exact hEF
  have hg : holP E ∉ Subgroup.center SU₂ := fun hc => h E rfl ⟨_, hc, rfl⟩
  obtain ⟨α, hα⟩ := exists_aut E (circleP 1) (rotSU (holP E) hg t) (rot_comm E hg t)
  let π := FundamentalGroupoid.map cutP.proj
  let θ₁ : π ⋙ F ≅ π ⋙ E := Functor.isoWhiskerLeft π φ.symm
  let θ₂ : π ⋙ F ≅ π ⋙ E := Functor.isoWhiskerLeft π (φ.symm ≪≫ α)
  let η : π ⋙ F ≅ π ⋙ E := NatIso.ofComponents
    (fun c => cond (side c.as) (θ₂.app c) (θ₁.app c)) (by
      intro c d f
      have hs := side_eq f
      cases hc : side c.as
      · rw [hc] at hs
        simp only [← hs, cond_false]
        exact θ₁.hom.naturality f
      · rw [hc] at hs
        simp only [← hs, cond_true]
        exact θ₂.hom.naturality f)
  refine ⟨isEmbedding_circleP, η, ?_⟩
  intro yp hyp ym hym hp hm
  obtain ⟨zp, hzp⟩ := hyp
  obtain ⟨zm, hzm⟩ := hym
  have sp : side yp = false := by simp only [side, ← hzp]; rfl
  have sm : side ym = true := by simp only [side, ← hzm]; rfl
  have key : ∀ (X : F ⟶ E) (z : punctured), z = circleP 1 →
      (X.app (FundamentalGroupoid.mk z) : SU₂) = X.app (FundamentalGroupoid.mk (circleP 1)) := by
    rintro X z rfl; rfl
  have ep : (η.hom.app ⟨yp⟩ : SU₂) = φ.inv.app (FundamentalGroupoid.mk (circleP 1)) := by
    simp only [η, NatIso.ofComponents_hom_app, sp, cond_false]
    exact Eq.trans rfl (key φ.inv _ hp)
  have em : (η.hom.app ⟨ym⟩ : SU₂) =
      (φ.inv ≫ α.hom).app (FundamentalGroupoid.mk (circleP 1)) := by
    simp only [η, NatIso.ofComponents_hom_app, sm, cond_true]
    exact Eq.trans rfl (key (φ.inv ≫ α.hom) _ hm)
  rw [ep, em, NatTrans.comp_app, SingleObj.comp_as_mul, hα]
  rfl

/-- The flat bundle of a representation `ρ` of `π₁(X, x₀)`, `X` path-connected: transport along
`p : c → d` is `ρ(γ_c · p · γ_d⁻¹)` for chosen paths `γ` from `x₀`. -/
def ofRep {X : Type*} [TopologicalSpace X] [PathConnectedSpace X] {G : Type*} [Group G]
    (x₀ : X) (ρ : FundamentalGroup X x₀ →* G) : FundamentalGroupoid X ⥤ SingleObj G where
  obj _ := SingleObj.star G
  map {c d} f :=
    let γ : ∀ c : FundamentalGroupoid X, FundamentalGroupoid.mk x₀ ⟶ c := fun c =>
      Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath x₀ c.as)
    ρ (γ c ≫ f ≫ inv (γ d))
  map_id c := by
    simp only [Category.id_comp, IsIso.hom_inv_id]
    exact ρ.map_one
  map_comp {c d e} f g := by
    simp only [SingleObj.comp_as_mul]
    rw [← map_mul]
    congr 1
    rw [End.mul_def]
    simp only [Category.assoc, IsIso.inv_hom_id_assoc]

/-- `ofRep` has holonomy `ρ(ℓ)` around a loop `ℓ` at `x₀` when `π₁(X, x₀)` is abelian. -/
theorem ofRep_map_loop {X : Type*} [TopologicalSpace X] [PathConnectedSpace X] {G : Type*}
    [Group G] (x₀ : X) (ρ : FundamentalGroup X x₀ →* G)
    (hcomm : ∀ a b : FundamentalGroup X x₀, a * b = b * a) (ℓ : FundamentalGroup X x₀) :
    homVal ((ofRep x₀ ρ).map ℓ) = ρ ℓ := by
  show ρ (_ ≫ ℓ ≫ inv _) = ρ ℓ
  congr 1
  rw [← Category.assoc]
  have h : ∀ γ : FundamentalGroupoid.mk x₀ ⟶ FundamentalGroupoid.mk x₀, γ ≫ ℓ = ℓ ≫ γ :=
    fun γ => hcomm ℓ γ
  rw [h, Category.assoc, IsIso.hom_inv_id, Category.comp_id]

/-- `diag(e^{w/4}, e^{−w/4}) ∈ SU(2)` for `Re w = 0`. -/
def diagSU (w : ℂ) (hw : w.re = 0) : SU₂ :=
  ⟨!![Complex.exp (w / 4), 0; 0, Complex.exp (-(w / 4))], by
    have hc : (starRingEnd ℂ) (w / 4) = -(w / 4) := by
      rw [map_div₀, map_ofNat]
      apply Complex.ext <;> simp [hw, Complex.div_ofNat_re, Complex.div_ofNat_im, neg_div]
    refine Matrix.mem_specialUnitaryGroup_iff.2 ⟨Matrix.mem_unitaryGroup_iff'.2 ?_, ?_⟩
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Matrix.star_apply, ← Complex.exp_conj, hc, ← Complex.exp_add]
    · simp [Matrix.det_fin_two, ← Complex.exp_add]⟩

theorem re_eq_zero_of_mem {w : ℂ} (hw : w ∈ AddSubgroup.zmultiples (2 * Real.pi * Complex.I)) :
    w.re = 0 := by
  obtain ⟨n, rfl⟩ := AddSubgroup.mem_zmultiples_iff.1 hw
  simp

theorem diagSU_eq {u v : ℂ} (hu : u.re = 0) (hv : v.re = 0) (h : u = v) :
    diagSU u hu = diagSU v hv := by
  subst h; rfl

theorem diagSU_zero : diagSU 0 (by simp) = 1 := by
  apply Subtype.ext
  show !![_, _; _, _] = 1
  ext i j; fin_cases i <;> fin_cases j <;> simp

theorem diagSU_add (u v : ℂ) (hu : u.re = 0) (hv : v.re = 0) :
    diagSU (u + v) (by simp [hu, hv]) = diagSU u hu * diagSU v hv := by
  apply Subtype.ext
  show !![_, _; _, _] = !![_, _; _, _] * !![_, _; _, _]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, add_div, Complex.exp_add, mul_comm]

/-- The deck group character `2πin ↦ diag(iⁿ, (−i)ⁿ)`. -/
def deckChar :
    (Multiplicative (AddSubgroup.zmultiples (2 * Real.pi * Complex.I)))ᵐᵒᵖ →* SU₂ where
  toFun g := diagSU ((g.unop.toAdd : ℂ)) (re_eq_zero_of_mem g.unop.toAdd.2)
  map_one' := (diagSU_eq _ (by simp) (by simp)).trans diagSU_zero
  map_mul' a b := (diagSU_eq _ (by
    simp [re_eq_zero_of_mem a.unop.toAdd.2, re_eq_zero_of_mem b.unop.toAdd.2]) (by
    simp only [MulOpposite.unop_mul, toAdd_mul, AddSubgroup.coe_add]; exact add_comm _ _)).trans
    (diagSU_add _ _ (re_eq_zero_of_mem a.unop.toAdd.2) (re_eq_zero_of_mem b.unop.toAdd.2))

/-- The covering `exp : ℂ → ℝ² ∖ {0}`. -/
abbrev pExp : ℂ → punctured :=
  puncturedHomeo ∘ fun z : ℂ ↦ (⟨_, z.exp_ne_zero⟩ : {z : ℂ // z ≠ 0})

theorem hpM : IsQuotientCoveringMap pExp
    (Multiplicative (AddSubgroup.zmultiples (2 * Real.pi * Complex.I))) :=
  isAddQuotientCoveringMap_expPunctured.toMultiplicative

theorem pExp_apply (z : ℂ) : (pExp z : E²) = eP (Complex.exp z) := rfl

/-- `0 ∈ exp⁻¹(C(1))`. -/
def e₀ : pExp ⁻¹' {circleP 1} :=
  ⟨0, Subtype.ext (by rw [pExp_apply, Complex.exp_zero]; rfl)⟩

/-- `2πi ∈ exp⁻¹(C(1))`. -/
def e₁ : pExp ⁻¹' {circleP 1} :=
  ⟨2 * Real.pi * Complex.I, Subtype.ext (by rw [pExp_apply, Complex.exp_two_pi_mul_I]; rfl)⟩

/-- The straight path `t ↦ 2πit` from `0` to `2πi`, a lift of `C`. -/
def liftLine : Path (0 : ℂ) (2 * Real.pi * Complex.I) where
  toFun t := (t : ℂ) * (2 * Real.pi * Complex.I)
  continuous_toFun := by fun_prop
  source' := by simp
  target' := by simp

theorem monodromy_loopP : hpM.isCoveringMap.monodromy loopP e₀ = e₁ := by
  refine hpM.isCoveringMap.monodromy_eq_of_map_eq (Path.Homotopic.Quotient.mk liftLine) ?_
  refine congrArg Path.Homotopic.Quotient.mk (Path.ext (funext fun t => Subtype.ext ?_))
  show eP (Complex.exp ((t : ℂ) * (2 * Real.pi * Complex.I))) =
    eP (Circle.exp (2 * Real.pi * t))
  rw [Circle.coe_exp]
  congr 2
  push_cast; ring

/-- The representation `π₁(ℝ² ∖ {0}, C(1)) → SU(2)` sending `[C]` to `diag(i, −i)`. -/
def repP : FundamentalGroup punctured (circleP 1) →* SU₂ :=
  deckChar.comp (hpM.fundamentalGroupToMulOpposite e₀)

theorem repP_loopP :
    repP loopP = diagSU (2 * Real.pi * Complex.I) (re_eq_zero_of_mem
      (AddSubgroup.mem_zmultiples _)) := by
  have h : hpM.fundamentalGroupToMulOpposite e₀ loopP =
      MulOpposite.op (Multiplicative.ofAdd ⟨_, AddSubgroup.mem_zmultiples _⟩) := by
    rw [IsQuotientCoveringMap.fundamentalGroupToMulOpposite_apply_eq_Iff, monodromy_loopP]
    show (2 * Real.pi * Complex.I) + (0 : ℂ) = 2 * Real.pi * Complex.I
    rw [add_zero]
  simp only [repP, MonoidHom.comp_apply, h]
  rfl

/-- The flat bundle `E_i` with holonomy `diag(i, −i)` around the unit circle. -/
def bundleI : FlatSU2Bundle punctured := ofRep (circleP 1) repP

theorem holonomy_bundleI :
    bundleI.holonomy (Canon.Skein.loopPath circleP) = !![Complex.I, 0; 0, -Complex.I] := by
  have h := ofRep_map_loop (circleP 1) repP (fundamentalGroup_comm _) loopP
  show (homVal ((ofRep (circleP 1) repP).map loopP)).1 = _
  rw [h, repP_loopP]
  show !![Complex.exp (2 * Real.pi * Complex.I / 4), 0; 0,
    Complex.exp (-(2 * Real.pi * Complex.I / 4))] = _
  have hq : 2 * (Real.pi : ℂ) * Complex.I / 4 = Real.pi / 2 * Complex.I := by ring
  rw [hq, Complex.exp_neg, Complex.exp_pi_div_two_mul_I, Complex.inv_I]

/-- `M°_C ≠ ∅` for the unit circle of the punctured plane: the flow is not an empty action. -/
theorem nonCentralLocus_circleP_nonempty : (nonCentralLocus circleP).Nonempty := by
  refine ⟨⟦bundleI⟧, (mk_mem_nonCentralLocus_iff _ _).2 ?_⟩
  rw [holonomy_bundleI]
  rintro ⟨z, hz, hzI⟩
  let J : SU₂ := ⟨!![0, 1; -1, 0], Matrix.mem_specialUnitaryGroup_iff.2
    ⟨Matrix.mem_unitaryGroup_iff.2 (by
      ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Matrix.star_apply]),
    by simp [Matrix.det_fin_two]⟩⟩
  have hJ := congrArg (fun m : SU₂ => m.1 0 1) (Subgroup.mem_center_iff.1 hz J)
  simp only [Submonoid.coe_mul, hzI] at hJ
  have hJ' : Complex.I = -Complex.I := by
    simpa [J, Matrix.mul_apply] using hJ.symm
  have h2 : (2 : ℂ) * Complex.I = 0 := by linear_combination hJ'
  simp at h2

/-- MODEL: the Goldman twist flow along the unit circle `C` of the punctured plane `ℝ² ∖ {0}`,
cut into the punctured closed disc and the closed exterior. `π₁(ℝ² ∖ {0})` is abelian, so the
rotation `R_t` of the holonomy around `C` extends to an automorphism of the bundle over the
exterior and the reglued bundle `t.(E, θ)` is isomorphic to `(E, θ)`: `C` separates, and the flow
acts trivially on `M°_C`, which is non-empty (`nonCentralLocus_circleP_nonempty`: the bundle with
holonomy `diag(i, −i)` around `C`).
Catalogue: qt-def-goldman-twist-flow. -/
def twistFlowP : GoldmanTwistFlow circleP cutP where
  isEmbedding := isEmbedding_circleP
  act _ x := x
  act_zero _ := rfl
  act_add _ _ _ := rfl
  isGoldmanTwist t E F h hEF := isGoldmanTwist_of_eq t E F h hEF

/-- MODEL: the Goldman torus action of the one-curve family `{C}` (the unit circle) on the
punctured plane, `T^{C} = ℝ/ℤ` acting through the twist flow `twistFlowP` on
`M°(ℝ² ∖ {0}) = M°_C ≠ ∅` (trivially on classes, `C` being separating).
Catalogue: qt-def-goldman-torus-action-action-angle-torus-for-the-su-2-moduli. -/
def torusActionP :
    GoldmanTorusAction (S := punctured) (ι := Unit) (C := fun _ => circleP) (σ := fun _ => cutP)
      (fun _ => twistFlowP) where
  pairwise_disjoint i j h := absurd (Subsingleton.elim i j) h
  act _ x := x
  act_zero _ := rfl
  act_add _ _ _ := rfl
  act_single _ _ _ := rfl

/-- The torus action of `torusActionP` acts on a non-empty set. -/
theorem nonCentralLocus_iInter_nonempty :
    (⋂ _ : Unit, nonCentralLocus circleP).Nonempty := by
  rw [iInter_const]; exact nonCentralLocus_circleP_nonempty

end QT.Witnesses.Skein.CharacterVariety.TwistFlow

