/-
Tests for presentations of the base of a Seifert fibration as a free product.
-/
import Canon.Lemmas.FundamentalGroup.SolidTorus
import Canon.Lemmas.FundamentalGroup.Sphere
import Canon.Lemmas.Links3.Seifert.ProductTube
import Canon.Lemmas.Links3.Seifert.RegularTube
import Canon.Lemmas.Manifold3.SeifertInvariants.SphereTubes
import Canon.Published3.Seifert.BasePresentation
import Canon.Published3.Seifert.FibreClass.Sanity

/-!
# Tests for presentations of the base

The solid torus of type `(1, 2)` has one exceptional fibre, of multiplicity `2`, and its base has
the orbifold group `ℤ / 2`.
-/

namespace Published3.Seifert

namespace BasePresentationSanity

open Manifold3 FibreClassSanity SolidTorusOneTwo

/-- The solid torus `D² × S¹`. -/
abbrev 𝕋 : Type := Metric.closedBall (0 : ℂ) 1 × Circle

/-- The projection of the solid torus to the circle. -/
def turn : C(𝕋, Circle) := ⟨Prod.snd, continuous_snd⟩

/-- An embedded closed curve whose image is a fibre away from the core turns twice. -/
theorem degree_regular {γ : C(Circle, 𝕋)} (hi : Function.Injective γ) {c : 𝕋} (hc : (c.1 : ℂ) ≠ 0)
    (hr : Set.range γ = {y | fibredSolidTorus 1 2 c y}) :
    Circle.degree (turn.comp γ) = 2 ∨ Circle.degree (turn.comp γ) = -2 := by
  have hr' : Set.range γ = Set.range (fibreLoop 1 2 c) := by
    rw [hr]
    ext y
    exact mem_range_fibreLoop.symm
  have hd : Circle.degree (turn.comp (fibreLoop 1 2 c)) = 2 := by
    have h := Circle.degree_zpow_mul_zpow (ContinuousMap.id _) (.const _ c.2) 2 1
    rw [Circle.degree_const, Circle.degree_id, mul_zero, add_zero, mul_one] at h
    refine (congrArg Circle.degree ?_).trans h
    ext θ
    simp [fibreLoop, turn]
  have hg := FundamentalGroup.representsLoop_circleClass γ
  have h₁ := (Circle.representsLoop_iff _ _).1 (hg.map turn)
  rcases hg.of_range_eq hi (injective_fibreLoop isCoprime_one_left hc) hr' with h | h
  · have h₂ := (Circle.representsLoop_iff _ _).1 (h.map turn)
    rw [hd, h₁] at h₂
    exact .inl (Multiplicative.ofAdd.injective h₂)
  · have h₂ := (Circle.representsLoop_iff _ _).1 (h.map turn)
    rw [hd, map_inv, map_inv, h₁] at h₂
    exact .inr (by simpa using congrArg (fun m : Multiplicative ℤ => -m.toAdd) h₂)

/-- An embedded closed curve in the core turns once. -/
theorem degree_core {γ : C(Circle, 𝕋)} (hi : Function.Injective γ) (h0 : ∀ θ, ((γ θ).1 : ℂ) = 0) :
    Circle.degree (turn.comp γ) = 1 ∨ Circle.degree (turn.comp γ) = -1 :=
  Circle.degree_eq_one_or_neg_one_of_injective _ fun θ η h =>
    hi (Prod.ext (Subtype.ext ((h0 θ).trans (h0 η).symm)) h)

/-- The fundamental group of the solid torus is infinite cyclic: a loop is sent to the number of its
turns. -/
noncomputable def winding (x : 𝕋) : FundamentalGroup 𝕋 x ≃* Multiplicative ℤ :=
  FundamentalGroup.homeoCircleProdEquiv (Homeomorph.prodComm _ _) x

theorem winding_eq {x : 𝕋} {g : FundamentalGroup 𝕋 x} {γ : C(Circle, 𝕋)}
    (h : FundamentalGroup.RepresentsLoop g γ) :
    winding x g = Multiplicative.ofAdd (Circle.degree (turn.comp γ)) :=
  h.homeoCircleProdEquiv_eq (Homeomorph.prodComm _ _)

variable {S : SeifertFibration 𝕋} (hS : S.fibres = fibredSolidTorus 1 2)
include hS

/-- The core of the solid torus of type `(1, 2)` is its only exceptional fibre. -/
theorem core_eq_coreTube (W : S.FibredTube) (hW : 2 ≤ W.α) : (coreTube hS).core = W.core := by
  have hc : W.centre ∈ W.core := ⟨_, rfl, rfl⟩
  by_cases h0 : (W.centre.1 : ℂ) = 0
  · have hc' : W.centre ∈ (coreTube hS).core := ⟨W.centre, h0, rfl⟩
    rw [core_eq W hc, core_eq _ hc']
  · exfalso
    have h₁ := degree_regular (coreLoop_injective_range W).1 h0
      ((coreLoop_injective_range W).2.trans ((core_eq W hc).trans (by rw [hS])))
    have h₂ : Circle.degree (turn.comp (boundaryFibre W)) =
        Circle.degree (turn.comp (coreLoop W)) * W.α := by
      rw [Circle.degree_eq_of_homotopic (.comp (.refl turn) (boundaryFibre_homotopic W)),
        ← ContinuousMap.comp_assoc, Circle.degree_comp]
      exact congrArg _ (Circle.degree_zpow W.α)
    have h₃ : Circle.degree (turn.comp (boundaryFibre W)) ∈ ({1, -1, 2, -2} : Set ℤ) := by
      by_cases hb : ((W.boundaryPoint (1, 1)).1 : ℂ) = 0
      · have hb' (θ : Circle) : ((boundaryFibre W θ).1 : ℂ) = 0 := by
          obtain ⟨η, h, -⟩ : fibredSolidTorus 1 2 (W.boundaryPoint (1, 1)) (boundaryFibre W θ) :=
            hS ▸ (mem_range_boundaryFibre W).1 ⟨θ, rfl⟩
          rw [h, hb, mul_zero]
        rcases degree_core (boundaryFibre_injective W) hb' with h | h <;> simp [h]
      · rcases degree_regular (boundaryFibre_injective W) hb (by
          ext y
          rw [mem_range_boundaryFibre, hS]
          rfl) with h | h <;> simp [h]
    rw [h₂] at h₃
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h₃
    rcases h₁ with h | h <;> rw [h] at h₃ <;> omega

/-- The classes of the regular fibres of the solid torus of type `(1, 2)` turn twice. -/
theorem winding_regular {x : 𝕋} {g : FundamentalGroup 𝕋 x} (h : IsRegularFibreClass S g) :
    winding x g = Multiplicative.ofAdd 2 ∨ winding x g = Multiplicative.ofAdd (-2) := by
  obtain ⟨-, γ, -, -, -, hg⟩ := id h
  have e : winding x g = Circle.fundamentalGroupEquiv x.2
      (FundamentalGroup.map ⟨Prod.snd, continuous_snd⟩ x g) :=
    (winding_eq hg).trans ((Circle.representsLoop_iff _ _).1 (hg.map turn)).symm
  rw [e]
  exact winding_one_two hS h

theorem exists_regular (x : 𝕋) :
    ∃ g : FundamentalGroup 𝕋 x, IsRegularFibreClass S g ∧ winding x g = Multiplicative.ofAdd 2 := by
  have := FundamentalGroup.pathConnectedSpace_of_circleProd
    (Homeomorph.prodComm (Metric.closedBall (0 : ℂ) 1) Circle)
  obtain ⟨g, hg⟩ := FundamentalGroup.exists_representsLoop x (coreLoop (regularTube hS))
  have h : IsRegularFibreClass S g := ⟨regularTube hS, coreLoop _, rfl,
    (coreLoop_injective_range _).1, (coreLoop_injective_range _).2, hg⟩
  rcases winding_regular hS h with h' | h'
  · exact ⟨g, h, h'⟩
  · exact ⟨g⁻¹, isRegularFibreClass_inv h, by rw [map_inv, h']; rfl⟩

omit hS in
/-- A free product with a trivial group and one more factor is that factor. -/
theorem surjective_factor (G : Type*) [Group G] : Function.Surjective
    ((Monoid.Coprod.inr (M := FreeGroup (Fin 0)) (N := Monoid.CoprodI fun _ : Fin 1 => G)).comp
      (Monoid.CoprodI.of (M := fun _ : Fin 1 => G) (i := 0))) := by
  intro y
  induction y using Monoid.Coprod.induction_on with
  | inl m => exact ⟨1, by simp [Subsingleton.elim m 1]⟩
  | inr n =>
    induction n using Monoid.CoprodI.induction_on with
    | one => exact ⟨1, by simp⟩
    | of i m =>
      obtain rfl := Subsingleton.elim i 0
      exact ⟨m, rfl⟩
    | mul a b ha hb =>
      obtain ⟨a', ha⟩ := ha
      obtain ⟨b', hb⟩ := hb
      exact ⟨a' * b', by rw [map_mul, ha, hb, map_mul]⟩
  | mul a b ha hb =>
    obtain ⟨a', ha⟩ := ha
    obtain ⟨b', hb⟩ := hb
    exact ⟨a' * b', by rw [map_mul, ha, hb]⟩

/-- The homomorphism which counts the turns modulo `2`. -/
noncomputable def turnsModTwo (x : 𝕋) : FundamentalGroup 𝕋 x →*
    Monoid.Coprod (FreeGroup (Fin 0)) (Monoid.CoprodI fun _ : Fin 1 => Multiplicative (ZMod 2)) :=
  (Monoid.Coprod.inr.comp (Monoid.CoprodI.of (i := 0))).comp
    ((Int.castAddHom (ZMod 2)).toMultiplicative.comp (winding x).toMonoidHom)

omit hS in
theorem turnsModTwo_eq_one_iff {x : 𝕋} (g : FundamentalGroup 𝕋 x) :
    turnsModTwo x g = 1 ↔ 2 ∣ (winding x g).toAdd := by
  have h : Function.Injective ((Monoid.Coprod.inr (M := FreeGroup (Fin 0))
      (N := Monoid.CoprodI fun _ : Fin 1 => Multiplicative (ZMod 2))).comp
        (Monoid.CoprodI.of (M := fun _ : Fin 1 => Multiplicative (ZMod 2)) (i := 0))) :=
    Monoid.Coprod.inr_injective.comp (Monoid.CoprodI.of_injective 0)
  refine (map_eq_one_iff _ h).trans ?_
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2 :)

theorem ker_turnsModTwo (x : 𝕋) :
    (turnsModTwo x).ker = Subgroup.normalClosure {g | IsRegularFibreClass S g} := by
  refine le_antisymm (fun g hg => ?_) (Subgroup.normalClosure_le_normal fun g hg => ?_)
  · obtain ⟨m, hm⟩ := (turnsModTwo_eq_one_iff g).1 hg
    obtain ⟨g₀, h₀, h₀'⟩ := exists_regular hS x
    have e : g = g₀ ^ m := (winding x).injective (by
      rw [map_zpow, h₀', ← ofAdd_zsmul, smul_eq_mul, mul_comm, ← hm, ofAdd_toAdd])
    have h : g₀ ∈ Subgroup.normalClosure {g | IsRegularFibreClass S g} :=
      Subgroup.subset_normalClosure (Set.mem_ofPred_eq ▸ h₀)
    rw [e]
    exact zpow_mem h m
  · refine (turnsModTwo_eq_one_iff g).2 ?_
    rcases winding_regular hS hg with h | h <;> rw [h]
    · exact dvd_rfl
    · exact ⟨-1, rfl⟩

omit hS in
theorem turnsModTwo_eq {x : 𝕋} {g : FundamentalGroup 𝕋 x}
    (h : winding x g = Multiplicative.ofAdd 1) :
    turnsModTwo x g = Monoid.Coprod.inr (Monoid.CoprodI.of
      (M := fun _ : Fin 1 => Multiplicative (ZMod 2)) (i := 0) (Multiplicative.ofAdd 1)) := by
  have e : turnsModTwo x g = Monoid.Coprod.inr (Monoid.CoprodI.of
      (M := fun _ : Fin 1 => Multiplicative (ZMod 2)) (i := 0)
        (Multiplicative.ofAdd (((winding x g).toAdd : ℤ) : ZMod 2))) := rfl
  rw [e, h, toAdd_ofAdd, Int.cast_one]

/-- The solid torus of type `(1, 2)` has one exceptional fibre, the core, and the orbifold group of
its base is cyclic of order `2`. -/
theorem isBasePresentation_turnsModTwo (x : 𝕋) :
    IsBasePresentation (k := 0) (fun _ : Fin 1 => coreTube hS) (turnsModTwo x) where
  exists_core_eq W hW := ⟨0, core_eq_coreTube hS W hW⟩
  surjective := by
    have h : Function.Surjective (Int.castAddHom (ZMod 2)).toMultiplicative :=
      ZMod.intCast_surjective
    exact (surjective_factor _).comp (h.comp (winding x).surjective)
  ker_eq := ker_turnsModTwo hS x
  isConj_core i g hg := by
    obtain rfl := Subsingleton.elim i 0
    have h : winding x g = Multiplicative.ofAdd 1 :=
      (winding_eq hg).trans (congrArg _ Circle.degree_id)
    exact ⟨1, 1, (SemiconjBy.one_left _).trans (turnsModTwo_eq h)⟩

omit hS in
/-- The solid torus of type `(1, 2)` has a presentation of its base with one cyclic factor. -/
theorem exists_isBasePresentation_solidTorus :
    ∃ (S : SeifertFibration (Metric.closedBall (0 : ℂ) 1 × Circle)) (V : Fin 1 → S.FibredTube)
      (x : Metric.closedBall (0 : ℂ) 1 × Circle), S.fibres = fibredSolidTorus 1 2 ∧
        ∃ φ, IsBasePresentation (k := 0) (x := x) V φ := by
  obtain ⟨S, hS⟩ := exists_fibration
  exact ⟨S, fun _ => coreTube hS, (⟨0, Metric.mem_closedBall_self zero_le_one⟩, 1), hS,
    turnsModTwo _, isBasePresentation_turnsModTwo hS _⟩

/-! ### The solid torus fibred as a product -/

omit hS in
/-- In the solid torus fibred as a product the regular fibres generate the fundamental group. -/
theorem normalClosure_product (hS : S.fibres = fibredSolidTorus 0 1) (x : 𝕋) :
    Subgroup.normalClosure {g : FundamentalGroup 𝕋 x | IsRegularFibreClass S g} = ⊤ := by
  let P : S.FibredTube :=
    { toFun := id
      p := 0
      α := 1
      isClosedEmbedding := .id
      isCoprime := isCoprime_one_right
      α_pos := one_pos
      comap_fibres := hS
      mem_range_of_rel := fun _ y _ _ => ⟨y, rfl⟩
      range_mem_nhdsSet := by simp }
  have := FundamentalGroup.pathConnectedSpace_of_circleProd
    (Homeomorph.prodComm (Metric.closedBall (0 : ℂ) 1) Circle)
  obtain ⟨g, hg⟩ := FundamentalGroup.exists_representsLoop x (coreLoop P)
  have h₁ : winding x g = Multiplicative.ofAdd 1 :=
    (winding_eq hg).trans (congrArg _ Circle.degree_id)
  have h₂ : g ∈ Subgroup.normalClosure {g | IsRegularFibreClass S g} :=
    Subgroup.subset_normalClosure
      ⟨P, _, rfl, (coreLoop_injective_range P).1, (coreLoop_injective_range P).2, hg⟩
  refine (Subgroup.eq_top_iff' _).2 fun a => ?_
  have e : a = g ^ (winding x a).toAdd := (winding x).injective (by
    rw [map_zpow, h₁, ← ofAdd_zsmul, smul_eq_mul, mul_one, ofAdd_toAdd])
  rw [e]
  exact zpow_mem h₂ _

omit hS in
/-- The base of the product is a disc, and its group is trivial. -/
theorem isBasePresentation_product (hS : S.fibres = fibredSolidTorus 0 1) (x : 𝕋) :
    IsBasePresentation (r := 0) (k := 0) (S := S) (x := x) Fin.elim0 1 where
  exists_core_eq W hW := by
    rw [multiplicity_eq_one_of_product hS W] at hW
    exact absurd hW (by decide)
  surjective y := ⟨1, by
    rw [map_one]
    induction y using Monoid.Coprod.induction_on with
    | inl m => rw [Subsingleton.elim m 1, map_one]
    | inr n =>
      induction n using Monoid.CoprodI.induction_on with
      | one => rw [map_one]
      | of i m => exact i.elim0
      | mul a b ha hb => rw [map_mul, ← ha, ← hb, mul_one]
    | mul a b ha hb => rw [← ha, ← hb, mul_one]⟩
  ker_eq := (normalClosure_product hS x).symm ▸ MonoidHom.ker_one
  isConj_core i := i.elim0

omit hS in
/-- So the group of its base has no free factor. -/
theorem rank_eq_zero_of_product {S : SeifertFibration (Metric.closedBall (0 : ℂ) 1 × Circle)}
    (hS : S.fibres = fibredSolidTorus 0 1) {r k : ℕ} {V : Fin r → S.FibredTube}
    {x : Metric.closedBall (0 : ℂ) 1 × Circle}
    {φ : FundamentalGroup (Metric.closedBall (0 : ℂ) 1 × Circle) x →*
      Monoid.Coprod (FreeGroup (Fin k)) (Monoid.CoprodI fun i => Multiplicative (ZMod (V i).α))}
    (h : IsBasePresentation V φ) : k = 0 := by
  by_contra hk
  obtain ⟨g, hg⟩ := h.surjective (.inl (.of ⟨0, Nat.pos_of_ne_zero hk⟩))
  have h₁ : φ g = 1 := by
    rw [← MonoidHom.mem_ker, h.ker_eq, normalClosure_product hS]
    exact Subgroup.mem_top g
  exact FreeGroup.of_ne_one _
    (Monoid.Coprod.inl_injective (hg.symm.trans (h₁.trans (map_one _).symm)))

/-! ### Closed manifolds -/

omit hS in
/-- On a simply connected Seifert fibred space with such a presentation all cyclic factors are
trivial. -/
theorem eq_one_of_simplyConnectedSpace {M : Type*} [TopologicalSpace M] [SimplyConnectedSpace M]
    {S : SeifertFibration M} {r k : ℕ} {V : Fin r → S.FibredTube} {x : M}
    {φ : FundamentalGroup M x →*
      Monoid.Coprod (FreeGroup (Fin k)) (Monoid.CoprodI fun i => Multiplicative (ZMod (V i).α))}
    (h : IsBasePresentation V φ) (i : Fin r) : (V i).α = 1 := by
  have h₁ := h.surjective.subsingleton
  have h₂ := (Monoid.Coprod.inr_injective (M := FreeGroup (Fin k))
    (N := Monoid.CoprodI fun i => Multiplicative (ZMod (V i).α))).subsingleton
  exact ZMod.subsingleton_iff.1
    (Monoid.CoprodI.of_injective (M := fun i => Multiplicative (ZMod (V i).α)) i).subsingleton

omit hS in
/-- The three-sphere, fibred with one exceptional fibre of multiplicity `2`, has no such
presentation: its base is closed. -/
theorem not_isBasePresentation_sphere {r k : ℕ} (V : Fin r → SphereOneTwo.fibration.FibredTube)
    {x : SphereOneTwo.S3} (φ : FundamentalGroup SphereOneTwo.S3 x →*
      Monoid.Coprod (FreeGroup (Fin k)) (Monoid.CoprodI fun i => Multiplicative (ZMod (V i).α))) :
    ¬ IsBasePresentation V φ := by
  intro h
  have : SimplyConnectedSpace SphereOneTwo.S3 :=
    EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
  obtain ⟨i, hi⟩ := h.exists_core_eq SphereOneTwo.singularTube le_rfl
  have hα := SeifertFibration.multiplicity_unique (V i).isClosedEmbedding
    SphereOneTwo.singularTube.isClosedEmbedding (V i).isCoprime SphereOneTwo.singularTube.isCoprime
    (V i).comap_fibres SphereOneTwo.singularTube.comap_fibres
    SphereOneTwo.singularTube.range_mem_nhdsSet hi
  rw [eq_one_of_simplyConnectedSpace h i] at hα
  exact absurd hα (by decide)

end BasePresentationSanity

end Published3.Seifert
