/-
Tests for the fibres of a Seifert fibration as closed curves.
-/
import Canon.Lemmas.FurtherTheory.FibreMultiplicity
import Canon.Lemmas.FundamentalGroup.CircleFreeLoop
import Canon.Lemmas.FundamentalGroup.FreeLoopReparam
import Canon.Lemmas.Manifold3.CuspSeifertPiece
import Canon.Lemmas.Manifold3.SeifertProduct
import Canon.Manifold3.Models.SeifertSolidTorus
import Canon.Published3.Seifert.FibreClass

namespace Published3.Seifert

namespace FibreClassSanity

open Manifold3

variable {p q : ℤ} {x : Metric.closedBall (0 : ℂ) 1 × Circle}

/-! ### Fibres of the fibred solid torus -/

/-- The curve runs through the fibre of the point and through nothing else. -/
theorem mem_range_fibreLoop {y : Metric.closedBall (0 : ℂ) 1 × Circle} :
    y ∈ Set.range (fibreLoop p q x) ↔ fibredSolidTorus p q x y := by
  constructor
  · rintro ⟨θ, rfl⟩
    exact ⟨θ, rfl, rfl⟩
  · rintro ⟨θ, h₁, h₂⟩
    exact ⟨θ, Prod.ext (Subtype.ext h₁.symm) h₂.symm⟩

theorem fibreLoop_one : fibreLoop p q x 1 = x :=
  Prod.ext (Subtype.ext (by simp [fibreLoop])) (by simp [fibreLoop])

/-- Away from the core the curve runs once around the fibre. -/
theorem injective_fibreLoop (h : IsCoprime p q) (hx : (x.1 : ℂ) ≠ 0) :
    Function.Injective (fibreLoop p q x) := by
  intro θ η hθ
  have h₁ : θ ^ p = η ^ p := by
    have : ((θ ^ p : Circle) : ℂ) * (x.1 : ℂ) = (η ^ p : Circle) * (x.1 : ℂ) :=
      congrArg (fun y => (y.1 : ℂ)) hθ
    exact Circle.ext (mul_right_cancel₀ hx this)
  have h₂ : θ ^ q = η ^ q := mul_right_cancel (congrArg Prod.snd hθ)
  obtain ⟨a, b, hab⟩ := h
  calc θ = θ ^ (a * p + b * q) := by rw [hab, zpow_one]
    _ = η ^ (a * p + b * q) := by
      rw [zpow_add, zpow_add, mul_comm a, mul_comm b, zpow_mul, zpow_mul, zpow_mul, zpow_mul, h₁, h₂]
    _ = η := by rw [hab, zpow_one]

/-- In the fibred solid torus of type `(1, 2)` the curve through a point of the core runs around it
twice. -/
theorem fibreLoop_core (w θ : Circle) :
    fibreLoop 1 2 (⟨0, Metric.mem_closedBall_self zero_le_one⟩, w) θ =
      (⟨0, Metric.mem_closedBall_self zero_le_one⟩, θ ^ 2 * w) :=
  Prod.ext (Subtype.ext (by simp [fibreLoop])) (by simp [fibreLoop])

/-! ### Fibres of a fibred solid torus in a Seifert fibred space -/

section Tube

variable {M : Type*} [TopologicalSpace M] {S : SeifertFibration M} (V : S.FibredTube)

/-- The core runs once around the core fibre. -/
theorem coreLoop_injective_range :
    Function.Injective (coreLoop V) ∧ Set.range (coreLoop V) = V.core := by
  refine ⟨fun w w' h => congrArg Prod.snd (V.isClosedEmbedding.injective h), ?_⟩
  ext y
  constructor
  · rintro ⟨w, rfl⟩
    exact ⟨_, rfl, rfl⟩
  · rintro ⟨⟨z, w⟩, hz, rfl⟩
    exact ⟨w, congrArg V.toFun (Prod.ext (Subtype.ext hz.symm) rfl)⟩

/-- The fibre on the boundary is the fibre of the solid torus through `(1, 1)`. -/
theorem boundaryFibre_eq (θ : Circle) : boundaryFibre V θ = V.toFun (fibreLoop V.p V.α
    (⟨(1 : Circle), mem_closedBall_zero_iff.mpr (Circle.norm_coe 1).le⟩, 1) θ) :=
  congrArg V.toFun (Prod.ext (Subtype.ext (by simp [fibreLoop])) (by simp [fibreLoop]))

/-- The fibre on the boundary runs once around a fibre of the Seifert fibration. -/
theorem boundaryFibre_injective : Function.Injective (boundaryFibre V) := by
  intro θ η h
  rw [boundaryFibre_eq, boundaryFibre_eq] at h
  exact injective_fibreLoop V.isCoprime (by simp) (V.isClosedEmbedding.injective h)

theorem mem_range_boundaryFibre {y : M} :
    y ∈ Set.range (boundaryFibre V) ↔ S.fibres (V.boundaryPoint (1, 1)) y := by
  have key (z) : S.fibres (V.boundaryPoint (1, 1)) (V.toFun z) ↔ z ∈ Set.range (fibreLoop V.p V.α
      (⟨(1 : Circle), mem_closedBall_zero_iff.mpr (Circle.norm_coe 1).le⟩, 1)) := by
    rw [mem_range_fibreLoop, ← V.comap_fibres]
    rfl
  constructor
  · rintro ⟨θ, rfl⟩
    rw [boundaryFibre_eq, key]
    exact ⟨θ, rfl⟩
  · intro h
    obtain ⟨y, rfl⟩ := V.mem_range_of_rel _ _ h (Set.mem_range_self _)
    obtain ⟨θ, rfl⟩ := (key y).1 h
    exact ⟨θ, boundaryFibre_eq V θ⟩

/-- The fibre on the boundary is freely homotopic to the `α`-th power of the core. -/
theorem boundaryFibre_homotopic :
    (boundaryFibre V).Homotopic ((coreLoop V).comp ⟨fun w => w ^ V.α, continuous_pow _⟩) := by
  have hm (s : unitInterval) (θ : Circle) :
      ((unitInterval.symm s : ℝ) : ℂ) * (θ ^ V.p : Circle) ∈ Metric.closedBall (0 : ℂ) 1 := by
    rw [mem_closedBall_zero_iff, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (unitInterval.symm s).2.1]
    exact (unitInterval.symm s).2.2
  have hp : Continuous fun θ : Circle => θ ^ V.p := continuous_zpow V.p
  refine ⟨⟨⟨fun s => V.toFun (⟨_, hm s.1 s.2⟩, s.2 ^ V.α), ?_⟩, fun θ => ?_, fun θ => ?_⟩⟩
  · refine V.isClosedEmbedding.continuous.comp
      ((Continuous.subtype_mk ?_ _).prodMk (continuous_snd.pow _))
    exact (Complex.continuous_ofReal.comp (continuous_subtype_val.comp
      (unitInterval.continuous_symm.comp continuous_fst))).mul
        (continuous_subtype_val.comp (hp.comp continuous_snd))
  · exact congrArg V.toFun (Prod.ext (Subtype.ext (by simp)) rfl)
  · exact congrArg V.toFun (Prod.ext (Subtype.ext (by simp)) rfl)

/-- The core of a fibred solid torus is one fibre. -/
theorem core_eq {y : M} (hy : y ∈ V.core) : V.core = {y' | S.fibres y y'} := by
  obtain ⟨a, ha, rfl⟩ := hy
  have ha' : (a.1 : ℂ) = 0 := ha
  have h (b) : S.fibres (V.toFun a) (V.toFun b) ↔ fibredSolidTorus V.p V.α a b := by
    rw [← V.comap_fibres]
    rfl
  ext y
  constructor
  · rintro ⟨b, hb, rfl⟩
    have hb' : (b.1 : ℂ) = 0 := hb
    obtain ⟨θ, hθ⟩ := exists_zpow_eq (Int.natCast_ne_zero.2 V.α_pos.ne') (b.2 / a.2)
    exact (h b).2 ⟨θ, by simp [ha', hb'], by rw [hθ, div_mul_cancel]⟩
  · intro hy
    obtain ⟨b, rfl⟩ := V.mem_range_of_rel _ _ hy ⟨a, rfl⟩
    obtain ⟨θ, h₁, -⟩ := (h b).1 hy
    exact ⟨b, show (b.1 : ℂ) = 0 by rw [h₁, ha', mul_zero], rfl⟩

/-! ### The class of a regular fibre -/

variable {x : M} {g : FundamentalGroup M x}

theorem isRegularFibreClass_inv (h : IsRegularFibreClass S g) : IsRegularFibreClass S g⁻¹ := by
  obtain ⟨V, γ, hα, hi, hr, hg⟩ := h
  refine ⟨V, γ.comp ⟨fun z => z⁻¹, continuous_inv⟩, hα, hi.comp inv_injective, ?_,
    hg.inv fun z => rfl⟩
  rw [← hr]
  exact (Function.Surjective.range_comp inv_surjective γ)

theorem isRegularFibreClass_conj (h : IsRegularFibreClass S g) (a : FundamentalGroup M x) :
    IsRegularFibreClass S (a * g * a⁻¹) := by
  obtain ⟨V, γ, hα, hi, hr, hg⟩ := h
  exact ⟨V, γ, hα, hi, hr, hg.conj a⟩

end Tube

/-! ### The product of the plane with the circle -/

/-- The Seifert fibration of `ℂ × S¹` by the circles `{a} × S¹`. -/
noncomputable abbrev productFibration : SeifertFibration (ℂ × Circle) :=
  .prodCircle CuspSeifertPiece.hasDiscNhds_complex isOrientableManifold_complex_prod_circle

/-- The solid torus `D² × S¹` in `ℂ × S¹`. -/
def tube : productFibration.FibredTube where
  toFun y := (y.1, y.2)
  p := 0
  α := 1
  isClosedEmbedding := by
    exact (Metric.isClosed_closedBall.isClosedEmbedding_subtypeVal).prodMap .id
  isCoprime := isCoprime_one_right
  α_pos := one_pos
  comap_fibres := by
    ext y y'
    constructor
    · intro h
      have h' : (y.1 : ℂ) = y'.1 := h
      exact ⟨y'.2 / y.2, by simp [h'], by simp⟩
    · rintro ⟨θ, h, -⟩
      have h' : (y'.1 : ℂ) = y.1 := by simpa using h
      exact h'.symm
  mem_range_of_rel := by
    rintro _ y h ⟨z, rfl⟩
    have h' : (z.1 : ℂ) = y.1 := h
    exact ⟨(z.1, y.2), Prod.ext h' rfl⟩
  range_mem_nhdsSet := by
    rw [mem_nhdsSet_iff_forall]
    rintro _ ⟨z, hz, rfl⟩
    refine Filter.mem_of_superset ((Metric.isOpen_ball (x := (0 : ℂ)) (ε := 1)).preimage
      continuous_fst |>.mem_nhds ?_) fun y hy => ⟨(⟨y.1, Metric.ball_subset_closedBall hy⟩, y.2), rfl⟩
    have hz' : (z.1 : ℂ) = 0 := hz
    simp [hz']

/-- The circle `{0} × S¹` represents a regular fibre. -/
theorem isRegularFibreClass_circleClass :
    IsRegularFibreClass productFibration (FundamentalGroup.circleClass (coreLoop tube)) :=
  ⟨tube, coreLoop tube, rfl, (coreLoop_injective_range tube).1, (coreLoop_injective_range tube).2,
    FundamentalGroup.representsLoop_circleClass _⟩

/-- An element that is represented by a regular fibre of `ℂ × S¹` turns once around the circle, in
one of the two directions. -/
theorem winding_of_isRegularFibreClass {x : ℂ × Circle} {g : FundamentalGroup (ℂ × Circle) x}
    (h : IsRegularFibreClass productFibration g) :
    Circle.fundamentalGroupEquiv x.2 (FundamentalGroup.map ⟨Prod.snd, continuous_snd⟩ x g) =
        Multiplicative.ofAdd 1 ∨
      Circle.fundamentalGroupEquiv x.2 (FundamentalGroup.map ⟨Prod.snd, continuous_snd⟩ x g) =
        Multiplicative.ofAdd (-1) := by
  obtain ⟨V, γ, -, hi, hr, hg⟩ := h
  have hs : Function.Injective ((⟨Prod.snd, continuous_snd⟩ : C(ℂ × Circle, Circle)).comp γ) := by
    intro z z' hz
    have h₁ : γ z ∈ V.core := hr ▸ ⟨z, rfl⟩
    have h₂ : γ z' ∈ V.core := hr ▸ ⟨z', rfl⟩
    rw [core_eq V h₁] at h₂
    exact hi (Prod.ext h₂ hz)
  have hd := Circle.degree_eq_one_or_neg_one_of_injective _ hs
  have hw := (Circle.representsLoop_iff _ _).1 (hg.map ⟨Prod.snd, continuous_snd⟩)
  rcases hd with hd | hd
  · exact .inl (hw.trans (by rw [hd]))
  · exact .inr (hw.trans (by rw [hd]))

/-- The trivial element is not represented by a regular fibre of `ℂ × S¹`. -/
theorem not_isRegularFibreClass_one (x : ℂ × Circle) :
    ¬ IsRegularFibreClass productFibration (1 : FundamentalGroup (ℂ × Circle) x) := by
  intro h
  have := winding_of_isRegularFibreClass h
  rw [map_one, map_one] at this
  revert this
  decide

/-! ### The fibred solid torus of type `(1, 2)` -/

/-- The solid torus, fibred with type `(1, 2)`, as a fibred solid torus in itself. -/
def wholeTube {S : SeifertFibration (Metric.closedBall (0 : ℂ) 1 × Circle)}
    (hS : S.fibres = fibredSolidTorus 1 2) : S.FibredTube where
  toFun := id
  p := 1
  α := 2
  isClosedEmbedding := .id
  isCoprime := isCoprime_one_left
  α_pos := two_pos
  comap_fibres := hS
  mem_range_of_rel _ y _ _ := ⟨y, rfl⟩
  range_mem_nhdsSet := by simp

/-- In the solid torus fibred with type `(1, 2)` a regular fibre turns twice along the torus. So the
core, which turns once, is not a regular fibre. -/
theorem winding_one_two {S : SeifertFibration (Metric.closedBall (0 : ℂ) 1 × Circle)}
    (hS : S.fibres = fibredSolidTorus 1 2) {x : Metric.closedBall (0 : ℂ) 1 × Circle}
    {g : FundamentalGroup (Metric.closedBall (0 : ℂ) 1 × Circle) x} (h : IsRegularFibreClass S g) :
    Circle.fundamentalGroupEquiv x.2 (FundamentalGroup.map ⟨Prod.snd, continuous_snd⟩ x g) =
        Multiplicative.ofAdd 2 ∨
      Circle.fundamentalGroupEquiv x.2 (FundamentalGroup.map ⟨Prod.snd, continuous_snd⟩ x g) =
        Multiplicative.ofAdd (-2) := by
  obtain ⟨V, γ, hα, hi, hr, hg⟩ := h
  have hc : V.centre ∈ V.core := ⟨_, rfl, rfl⟩
  have hz : (V.centre.1 : ℂ) ≠ 0 := by
    intro hz
    have hW : V.centre ∈ (wholeTube hS).core := ⟨V.centre, hz, rfl⟩
    have := SeifertFibration.multiplicity_unique V.isClosedEmbedding (wholeTube hS).isClosedEmbedding
      V.isCoprime (wholeTube hS).isCoprime V.comap_fibres (wholeTube hS).comap_fibres
      (wholeTube hS).range_mem_nhdsSet ((core_eq V hc).trans (core_eq _ hW).symm)
    rw [hα] at this
    exact absurd this (by simp [wholeTube])
  have hr' : Set.range γ = Set.range (fibreLoop 1 2 V.centre) := by
    rw [hr, core_eq V hc, hS]
    ext y
    exact mem_range_fibreLoop.symm
  have hd : Circle.degree ((⟨Prod.snd, continuous_snd⟩ : C(Metric.closedBall (0 : ℂ) 1 × Circle,
      Circle)).comp (fibreLoop 1 2 V.centre)) = 2 := by
    have h := Circle.degree_zpow_mul_zpow (ContinuousMap.id _) (.const _ V.centre.2) 2 1
    rw [Circle.degree_const, Circle.degree_id, mul_zero, add_zero, mul_one] at h
    refine (congrArg Circle.degree ?_).trans h
    ext θ
    simp [fibreLoop]
  rcases hg.of_range_eq hi (injective_fibreLoop isCoprime_one_left hz) hr' with hg | hg
  · exact .inl (((Circle.representsLoop_iff _ _).1 (hg.map ⟨Prod.snd, continuous_snd⟩)).trans
      (by rw [hd]))
  · refine .inr ?_
    have := (Circle.representsLoop_iff _ _).1 (hg.map ⟨Prod.snd, continuous_snd⟩)
    rw [hd, map_inv, map_inv] at this
    exact inv_injective this

/-- The solid torus is Seifert fibred with type `(1, 2)`. -/
theorem exists_fibration : ∃ S : SeifertFibration (Metric.closedBall (0 : ℂ) 1 × Circle),
    S.fibres = fibredSolidTorus 1 2 :=
  ⟨.ofLocalModels isOrientableManifold_solidTorus (fibredSolidTorus 1 2) fun _ =>
    ⟨Set.univ, 1, 2, Homeomorph.Set.univ _, Filter.univ_mem, fun _ _ _ _ => Set.mem_univ _,
      isCoprime_one_left, two_ne_zero, fun _ _ => Iff.rfl⟩, rfl⟩

/-- The core of the solid torus of type `(1, 2)` and a fibre on its boundary. -/
theorem exists_tube : ∃ (S : SeifertFibration (Metric.closedBall (0 : ℂ) 1 × Circle))
    (V : S.FibredTube), V.toFun = id ∧ V.p = 1 ∧ V.α = 2 ∧
      (∀ w, ((coreLoop V w).1 : ℂ) = 0 ∧ (coreLoop V w).2 = w) ∧
        ∀ θ, ((boundaryFibre V θ).1 : ℂ) = θ ∧ (boundaryFibre V θ).2 = θ ^ 2 := by
  obtain ⟨S, hS⟩ := exists_fibration
  refine ⟨S, wholeTube hS, rfl, rfl, rfl, fun w => ⟨rfl, rfl⟩, fun θ => ⟨?_, rfl⟩⟩
  exact congrArg Subtype.val (zpow_one θ)

/-- The core of the solid torus of type `(1, 2)` does not represent a regular fibre. -/
theorem exists_not_isRegularFibreClass :
    ∃ S : SeifertFibration (Metric.closedBall (0 : ℂ) 1 × Circle), S.fibres = fibredSolidTorus 1 2 ∧
      ¬ IsRegularFibreClass S (FundamentalGroup.circleClass
        (fibreLoop 0 1 (⟨0, Metric.mem_closedBall_self zero_le_one⟩, 1))) := by
  obtain ⟨S, hS⟩ := exists_fibration
  refine ⟨S, hS, fun h => ?_⟩
  have h₁ := (Circle.representsLoop_iff _ _).1
    ((FundamentalGroup.representsLoop_circleClass
      (fibreLoop 0 1 (⟨0, Metric.mem_closedBall_self zero_le_one⟩, 1))).map
        ⟨Prod.snd, continuous_snd⟩)
  rw [(congrArg Circle.degree (by ext θ; simp [fibreLoop])).trans Circle.degree_id] at h₁
  rcases winding_one_two hS h with h₂ | h₂
  · exact absurd (h₁.symm.trans h₂) (by decide)
  · exact absurd (h₁.symm.trans h₂) (by decide)

end FibreClassSanity

end Published3.Seifert
