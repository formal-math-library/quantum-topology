import Canon.Skein.Cluster.FockGoncharov.MutationIso
import Canon.Skein.Cluster.FockGoncharov.Scheme


noncomputable section

open CategoryTheory AlgebraicGeometry Module

namespace AlgebraicGeometry

namespace PositiveTorus

variable (H : PositiveTorus) {L : Type*} [CommRing L]

def pointOf (φ : (torusScheme ℚ H.Λ).functionField →+* L) : H.Λ →+ Additive Lˣ where
  toFun v := .ofMul
    (((Units.map (φ.comp (algebraMap (AddMonoidAlgebra ℚ H.Λ) _)).toMonoidHom).comp
      (AddMonoidAlgebra.of ℚ H.Λ).toHomUnits) (Multiplicative.ofAdd v))
  map_zero' := congrArg Additive.ofMul (MonoidHom.map_one _)
  map_add' v w := congrArg Additive.ofMul
    (MonoidHom.map_mul _ (Multiplicative.ofAdd v) (Multiplicative.ofAdd w))

theorem pointOf_apply (φ : (torusScheme ℚ H.Λ).functionField →+* L) (v : H.Λ) :
    ((H.pointOf φ v).toMul : L) = φ (algebraMap _ _ (AddMonoidAlgebra.single v (1 : ℚ))) :=
  rfl

end PositiveTorus

theorem PositiveBirationalIso.ext_character {H₁ H₂ : PositiveTorus}
    (ψ φ : PositiveBirationalIso H₁ H₂)
    (h : ∀ v : H₂.Λ,
      ψ.pullback (algebraMap (AddMonoidAlgebra ℚ H₂.Λ) _ (AddMonoidAlgebra.single v 1)) =
        φ.pullback (algebraMap (AddMonoidAlgebra ℚ H₂.Λ) _ (AddMonoidAlgebra.single v 1))) :
    ψ = φ := by
  apply PositiveBirationalIso.ext
  apply RingEquiv.toRingHom_injective
  apply IsLocalization.ringHom_ext (nonZeroDivisors (AddMonoidAlgebra ℚ H₂.Λ))
  apply AddMonoidAlgebra.ringHom_ext
  · intro r
    have hq : (ψ.pullback.toRingHom.comp (algebraMap (AddMonoidAlgebra ℚ H₂.Λ) _)).comp
        AddMonoidAlgebra.singleZeroRingHom =
        (φ.pullback.toRingHom.comp (algebraMap (AddMonoidAlgebra ℚ H₂.Λ) _)).comp
        AddMonoidAlgebra.singleZeroRingHom := Subsingleton.elim _ _
    exact congrArg (fun f => f r) hq
  · intro v
    exact h v

end AlgebraicGeometry

namespace ClusterEnsemble.LatticeSeed

variable {I : Type} [Fintype I] [DecidableEq I] {Λ : Type} [AddCommGroup Λ]

def mapPoint {K L : Type*} [CommRing K] [CommRing L] (φ : K →+* L) {M : Type*} [AddCommGroup M]
    (x : M →+ Additive Kˣ) : M →+ Additive Lˣ :=
  (Units.map φ.toMonoidHom).toAdditive.comp x

theorem mapPoint_apply {K L : Type*} [CommRing K] [CommRing L] (φ : K →+* L) {M : Type*}
    [AddCommGroup M] (x : M →+ Additive Kˣ) (v : M) :
    ((mapPoint φ x v).toMul : L) = φ ((x v).toMul : K) :=
  rfl

theorem mapPoint_pointOf (H : PositiveTorus) {K L : Type*} [CommRing K] [CommRing L]
    (φ : K →+* L) (ψ : (torusScheme ℚ H.Λ).functionField →+* K) :
    mapPoint φ (H.pointOf ψ) = H.pointOf (φ.comp ψ) :=
  rfl

def xPoint (s : LatticeSeed I Λ) {L : Type*} [CommRing L]
    (φ : (torusScheme ℚ s.xPositive.Λ).functionField →+* L) : Λ →+ Additive Lˣ :=
  s.xPositive.pointOf φ

def aPoint (s : LatticeSeed I Λ) {L : Type*} [CommRing L]
    (φ : (torusScheme ℚ s.aPositive.Λ).functionField →+* L) :
    s.quasidualLattice →+ Additive Lˣ :=
  s.aPositive.pointOf φ


theorem mutate_basis_apply (s : LatticeSeed I Λ) (k : I) (hk : k ∉ s.frozen) (i : I) :
    (s.mutate k hk).basis i =
    if i = k then -s.basis k else s.basis i + max ⌊s.toSeed.ε i k⌋ 0 • s.basis k :=
  s.basis.constr_basis ℤ _ i

omit [DecidableEq I] in
theorem ε_self (s : LatticeSeed I Λ) (k : I) : s.toSeed.ε k k = 0 := by
  have h := s.form_skew (s.basis k) (s.basis k)
  show s.form (s.basis k) (s.basis k) * s.d k = 0
  rw [show s.form (s.basis k) (s.basis k) = 0 by linarith, zero_mul]

omit [DecidableEq I] in
theorem exchangeExponent_eq_zero_of (s : LatticeSeed I Λ) (k : I) (hk : k ∉ s.frozen) (j : I)
    (h : s.toSeed.ε k j = 0) : s.toSeed.exchangeExponent k (Seed.integral_row hk) j = 0 := by
  have := s.toSeed.exchangeExponent_cast k (Seed.integral_row hk) j
  rw [h] at this
  exact_mod_cast this

omit [DecidableEq I] in
theorem exchangeExponent_self_eq_zero (s : LatticeSeed I Λ) (k : I) (hk : k ∉ s.frozen) :
    s.toSeed.exchangeExponent k (Seed.integral_row hk) k = 0 :=
  exchangeExponent_eq_zero_of s k hk k (ε_self s k)


open scoped Classical in
theorem ClusterStep.xMap_mapPoint {K L : Type*} [CommRing K] [CommRing L] (φ : K →+* L)
    {s t : LatticeSeed I Λ} (e : s.ClusterStep t) (x y : Λ →+ Additive Kˣ)
    (h : e.xMap K x = some y) : e.xMap L (mapPoint φ x) = some (mapPoint φ y) := by
  cases e with
  | mutate k hk =>
    simp only [ClusterStep.xMap] at h ⊢
    split_ifs at h with hx
    have hx' : IsUnit (1 + ((mapPoint φ x (s.basis k)).toMul : L)) := by
      rw [mapPoint_apply, ← map_one φ, ← map_add]
      exact hx.map φ
    rw [dif_pos hx']
    cases h
    congr 1
    refine AddMonoidHom.ext <| LinearMap.congr_fun
      (f := (s.xMutation k hk (mapPoint φ x) hx').toIntLinearMap)
      (g := (mapPoint φ (s.xMutation k hk x hx)).toIntLinearMap)
      ((s.mutate k hk).basis.ext fun i => ?_)
    apply Additive.toMul.injective
    have hu : ∀ q : IsUnit (1 + ((Units.map φ.toMonoidHom (x (s.basis k)).toMul : Lˣ) : L)),
        q.unit = Units.map φ.toMonoidHom hx.unit := fun q => by
      apply Units.ext
      simp only [IsUnit.unit_spec, Units.coe_map]
      rw [RingHom.toMonoidHom_eq_coe, MonoidHom.coe_coe, map_add, map_one]
    simp only [LatticeSeed.xMutation, AddMonoidHom.coe_toIntLinearMap,
      LinearMap.toAddMonoidHom_coe, Module.Basis.constr_basis, toMul_ofMul, mapPoint,
      AddMonoidHom.comp_apply, MonoidHom.toAdditive_apply_apply, hu]
    split_ifs <;> simp only [map_mul, map_inv, map_zpow]
  | iso f =>
    simp only [ClusterStep.xMap, Option.some.injEq] at h ⊢
    subst h
    rfl

omit [DecidableEq I] in
theorem xGeneric_eq_pointOf (s : LatticeSeed I Λ) :
    s.xGeneric = s.xPoint (RingHom.id _) :=
  rfl

omit [DecidableEq I] in
theorem xGeneric_isUnit (s : LatticeSeed I Λ) (k : I) :
    IsUnit (1 + ((s.xGeneric (s.basis k)).toMul :
      (torusScheme ℚ s.xPositive.Λ).functionField)) := by
  rw [isUnit_iff_ne_zero, ← map_one (algebraMap (AddMonoidAlgebra ℚ s.xPositive.Λ)
    (torusScheme ℚ s.xPositive.Λ).functionField)]
  erw [← map_add]
  exact (map_ne_zero_iff _ (IsFractionRing.injective _ _)).2
    (latticeTorus.elementaryFactor_ne_zero _)

theorem xExponent_basis_self (s : LatticeSeed I Λ) (k : I) (hk : k ∉ s.frozen) :
    ((s.mutate k hk).basis.constr ℤ fun i => if i = k then (0 : ℤ) else -⌊s.toSeed.ε i k⌋)
      (s.basis k) = 0 := by
  have hb : s.basis k = -(s.mutate k hk).basis k := by
    rw [mutate_basis_apply, if_pos rfl, neg_neg]
  rw [hb, map_neg, Basis.constr_basis, if_pos rfl, neg_zero]

theorem xMutationIso_pullback_single (s : LatticeSeed I Λ) (k : I) (hk : k ∉ s.frozen) (v : Λ) :
    (s.xMutationIso k hk).pullback (algebraMap (AddMonoidAlgebra ℚ s.xPositive.Λ)
      (torusScheme ℚ s.xPositive.Λ).functionField (AddMonoidAlgebra.single v (1 : ℚ))) =
    algebraMap (AddMonoidAlgebra ℚ s.xPositive.Λ) (torusScheme ℚ s.xPositive.Λ).functionField
      (AddMonoidAlgebra.single v (1 : ℚ)) *
    (1 + algebraMap (AddMonoidAlgebra ℚ s.xPositive.Λ) (torusScheme ℚ s.xPositive.Λ).functionField
      (AddMonoidAlgebra.single (s.basis k) (1 : ℚ))) ^
      ((s.mutate k hk).basis.constr ℤ fun i => if i = k then (0 : ℤ) else -⌊s.toSeed.ε i k⌋) v := by
  have h := (latticeTorus.elementaryPullback_algebraMap (Λ := s.xPositive.Λ) (m := s.basis k)
    (n := ((s.mutate k hk).basis.constr ℤ fun i => if i = k then (0 : ℤ)
      else -⌊s.toSeed.ε i k⌋).toAddMonoidHom) (xExponent_basis_self s k hk)
    (AddMonoidAlgebra.single v (1 : ℚ))).1
  erw [latticeTorus.algebraMap_elementaryLocHom] at h
  rw [map_add, map_one] at h
  exact h

theorem xMutationIso_pullback_eq_xMutation (s : LatticeSeed I Λ) (k : I) (hk : k ∉ s.frozen)
    (hx : IsUnit (1 + ((s.xGeneric (s.basis k)).toMul :
      (torusScheme ℚ s.xPositive.Λ).functionField))) (v : Λ) :
    (s.xMutationIso k hk).pullback (algebraMap (AddMonoidAlgebra ℚ s.xPositive.Λ)
      (torusScheme ℚ s.xPositive.Λ).functionField (AddMonoidAlgebra.single v (1 : ℚ))) =
      ((s.xMutation k hk s.xGeneric hx v).toMul :
        (torusScheme ℚ s.xPositive.Λ).functionField) := by
  let N : Λ →+ ℤ := ((s.mutate k hk).basis.constr ℤ fun i => if i = k then (0 : ℤ)
    else -⌊s.toSeed.ε i k⌋).toAddMonoidHom
  have hNb (i : I) : N ((s.mutate k hk).basis i) = if i = k then 0 else -⌊s.toSeed.ε i k⌋ :=
    (s.mutate k hk).basis.constr_basis ℤ (fun i => if i = k then (0 : ℤ)
      else -⌊s.toSeed.ε i k⌋) i
  have key (i : I) : (s.xGeneric + (zmultiplesHom _ (Additive.ofMul hx.unit)).comp N)
      ((s.mutate k hk).basis i) = s.xMutation k hk s.xGeneric hx ((s.mutate k hk).basis i) := by
    apply Additive.toMul.injective
    simp only [LatticeSeed.xMutation, LinearMap.toAddMonoidHom_coe, Basis.constr_basis,
      toMul_ofMul, AddMonoidHom.add_apply, AddMonoidHom.comp_apply, zmultiplesHom_apply,
      toMul_add, toMul_zsmul, hNb]
    by_cases hi : i = k
    · rw [hi, mutate_basis_apply, if_pos rfl, if_pos rfl, if_pos rfl, map_neg, toMul_neg,
        zpow_zero, mul_one]
    · rw [mutate_basis_apply, if_neg hi, if_neg hi, if_neg hi, map_add, map_zsmul, toMul_add,
        toMul_zsmul]
      split_ifs with hε
      · rw [max_eq_left hε.le, mul_zpow, inv_zpow', neg_neg, mul_assoc]
      · rw [max_eq_right (not_lt.mp hε), zpow_zero, mul_one]
  have hφ (v : Λ) : (s.xGeneric + (zmultiplesHom _ (Additive.ofMul hx.unit)).comp N) v =
      s.xMutation k hk s.xGeneric hx v :=
    LinearMap.congr_fun ((s.mutate k hk).basis.ext
      (f₁ := (s.xGeneric + (zmultiplesHom _ (Additive.ofMul hx.unit)).comp N).toIntLinearMap)
      (f₂ := (s.xMutation k hk s.xGeneric hx).toIntLinearMap) key) v
  have hR : ((s.xMutation k hk s.xGeneric hx v).toMul :
      (torusScheme ℚ s.xPositive.Λ).functionField) =
      algebraMap (AddMonoidAlgebra ℚ s.xPositive.Λ) (torusScheme ℚ s.xPositive.Λ).functionField
        (AddMonoidAlgebra.single v (1 : ℚ)) *
      (1 + algebraMap (AddMonoidAlgebra ℚ s.xPositive.Λ)
        (torusScheme ℚ s.xPositive.Λ).functionField
        (AddMonoidAlgebra.single (s.basis k) (1 : ℚ))) ^ N v := by
    rw [← hφ v, AddMonoidHom.add_apply, AddMonoidHom.comp_apply, zmultiplesHom_apply, toMul_add,
      toMul_zsmul, toMul_ofMul, Units.val_mul, Units.val_zpow_eq_zpow_val, IsUnit.unit_spec]
    rfl
  exact (xMutationIso_pullback_single s k hk v).trans hR.symm

theorem ClusterStep.xMap_xGeneric {s t : LatticeSeed I Λ} (e : s.ClusterStep t) :
    e.xMap _ s.xGeneric = some (t.xPoint e.xIso.pullback.toRingHom) := by
  cases e with
  | mutate k hk =>
    refine (dif_pos (xGeneric_isUnit s k)).trans (congrArg some (AddMonoidHom.ext fun v => ?_))
    apply Additive.toMul.injective
    apply Units.ext
    exact (xMutationIso_pullback_eq_xMutation s k hk (xGeneric_isUnit s k) v).symm
  | iso e =>
    refine congrArg some (AddMonoidHom.ext fun v => ?_)
    apply Additive.toMul.injective
    apply Units.ext
    have h := latticeTorus.monomialPullback_algebraMap (Λ₁ := s.xPositive.Λ)
      (Λ₂ := t.xPositive.Λ) (t.basis.equiv s.basis e.σ.symm).toAddEquiv
      (AddMonoidAlgebra.single v (1 : ℚ))
    replace h := h.trans (congrArg (algebraMap (AddMonoidAlgebra ℚ s.xPositive.Λ) _)
      (AddMonoidAlgebra.domCongr_single (R := ℚ) (A := ℚ) _ _ _))
    exact h.symm

theorem ClusterStep.xMap_pointOf {s t : LatticeSeed I Λ} (e : s.ClusterStep t) {L : Type*}
    [CommRing L] (φ : (torusScheme ℚ s.xPositive.Λ).functionField →+* L) :
    e.xMap L (s.xPoint φ) =
      some (t.xPoint (φ.comp e.xIso.pullback.toRingHom)) :=
  e.xMap_mapPoint φ s.xGeneric _ e.xMap_xGeneric


theorem comp_trans_toRingHom {A B C D : Type*} [Semiring A] [Semiring B] [Semiring C]
    [Semiring D] (φ : C →+* D) (g : A ≃+* B) (f : B ≃+* C) :
    φ.comp (g.trans f).toRingHom = (φ.comp f.toRingHom).comp g.toRingHom :=
  RingHom.ext fun _ => rfl

theorem ClusterTransformation.toriMap_cons_fst {L : Type*} [CommRing L] {s t u : LatticeSeed I Λ}
    (c : s.ClusterTransformation t) (e : t.ClusterStep u) (x : Λ →+ Additive Lˣ) :
    (ClusterTransformation.toriMap L (c.cons e : s.ClusterTransformation u)).1 x =
      ((c.toriMap L).1 x).bind (e.xMap L) :=
  rfl

theorem ClusterTransformation.toriMap_cons_snd {L : Type*} [CommRing L] {s t u : LatticeSeed I Λ}
    (c : s.ClusterTransformation t) (e : t.ClusterStep u)
    (a : s.quasidualLattice →+ Additive Lˣ) :
    (ClusterTransformation.toriMap L (c.cons e : s.ClusterTransformation u)).2 a =
      ((c.toriMap L).2 a).bind (e.aMap L) :=
  rfl

theorem lift_map_nil (F : LatticeSeed I Λ ⥤q PositiveTorus.Birational) (s : LatticeSeed I Λ) :
    (Quiver.FreeGroupoid.lift F).map
      (composePath ((Quiver.FreeGroupoid.of _).mapPath (Quiver.Path.nil :
        s.ClusterTransformation s))) = 𝟙 _ := by
  rw [Prefunctor.mapPath_nil, composePath_nil, CategoryTheory.Functor.map_id]

theorem lift_map_cons (F : LatticeSeed I Λ ⥤q PositiveTorus.Birational) {s t u : LatticeSeed I Λ}
    (c : s.ClusterTransformation t) (e : t.ClusterStep u) :
    (Quiver.FreeGroupoid.lift F).map (composePath ((Quiver.FreeGroupoid.of _).mapPath
      (c.cons e))) = (Quiver.FreeGroupoid.lift F).map
        (composePath ((Quiver.FreeGroupoid.of _).mapPath c)) ≫ F.map e := by
  rw [Prefunctor.mapPath_cons, composePath_cons, CategoryTheory.Functor.map_comp]
  exact congrArg _ (Category.id_comp _)


def xStep : LatticeSeed I Λ ⥤q PositiveTorus.Birational where
  obj s := (s.xPositive : PositiveTorus)
  map e := ClusterStep.xIso e

def xFree : Quiver.FreeGroupoid (LatticeSeed I Λ) ⥤ PositiveTorus.Birational :=
  Quiver.FreeGroupoid.lift xStep

abbrev ClusterTransformation.xPathIso {s t : LatticeSeed I Λ} (c : s.ClusterTransformation t) :
    PositiveBirationalIso s.xPositive t.xPositive :=
  xFree.map (composePath ((Quiver.FreeGroupoid.of _).mapPath c))

theorem xPathIso_nil (s : LatticeSeed I Λ) :
    (ClusterTransformation.xPathIso (Quiver.Path.nil : s.ClusterTransformation s)).pullback =
      RingEquiv.refl _ :=
  congrArg PositiveBirationalIso.pullback (lift_map_nil xStep s)

theorem xPathIso_cons {s t u : LatticeSeed I Λ} (c : s.ClusterTransformation t)
    (e : t.ClusterStep u) :
    (ClusterTransformation.xPathIso (c.cons e)).pullback =
      e.xIso.pullback.trans c.xPathIso.pullback :=
  congrArg PositiveBirationalIso.pullback (lift_map_cons xStep c e)

theorem ClusterTransformation.toriMap_fst_pointOf {s : LatticeSeed I Λ} {L : Type*} [CommRing L]
    (φ : (torusScheme ℚ s.xPositive.Λ).functionField →+* L) :
    {t : LatticeSeed I Λ} → (c : s.ClusterTransformation t) →
    (c.toriMap L).1 (s.xPoint φ) =
      some (t.xPoint (φ.comp c.xPathIso.pullback.toRingHom))
  | _, .nil => by
    rw [xPathIso_nil]
    rfl
  | _, .cons c e => by
    rw [ClusterTransformation.toriMap_cons_fst,
      ClusterTransformation.toriMap_fst_pointOf φ c, Option.bind_some]
    rw [e.xMap_pointOf, xPathIso_cons, comp_trans_toRingHom]

theorem xPathIso_eq_id {s : LatticeSeed I Λ} (c : s.ClusterTransformation s) (hc : c.IsTrivial) :
    xFree.map (composePath ((Quiver.FreeGroupoid.of _).mapPath c)) = 𝟙 _ := by
  have h := ((hc _).1 _ _ (c.toriMap_fst_pointOf (RingHom.id _))).symm
  refine PositiveBirationalIso.ext_character _ _ fun v => ?_
  exact (congrArg (fun y => ((y v).toMul : (torusScheme ℚ s.xPositive.Λ).functionField)) h).symm


theorem aPlus_mapPoint {K L : Type*} [CommRing K] [CommRing L] (φ : K →+* L)
    (s : LatticeSeed I Λ) (k : I) (hk : k ∉ s.frozen) (a : s.quasidualLattice →+ Additive Kˣ) :
    (s.toSeed.aPlus k (Seed.integral_row hk) fun j => (mapPoint φ a (s.quasidualBasis j)).toMul) =
      Units.map φ.toMonoidHom (s.toSeed.aPlus k (Seed.integral_row hk) fun j => (a (s.quasidualBasis j)).toMul) := by
  simp only [Seed.aPlus, map_prod, map_pow]
  rfl

theorem aMinus_mapPoint {K L : Type*} [CommRing K] [CommRing L] (φ : K →+* L)
    (s : LatticeSeed I Λ) (k : I) (hk : k ∉ s.frozen) (a : s.quasidualLattice →+ Additive Kˣ) :
    (s.toSeed.aMinus k (Seed.integral_row hk) fun j => (mapPoint φ a (s.quasidualBasis j)).toMul) =
      Units.map φ.toMonoidHom (s.toSeed.aMinus k (Seed.integral_row hk) fun j => (a (s.quasidualBasis j)).toMul) := by
  simp only [Seed.aMinus, map_prod, map_pow]
  rfl

open scoped Classical in
theorem ClusterStep.aMap_mapPoint {K L : Type*} [CommRing K] [CommRing L] (φ : K →+* L)
    {s t : LatticeSeed I Λ} (e : s.ClusterStep t) (a : s.quasidualLattice →+ Additive Kˣ)
    (b : t.quasidualLattice →+ Additive Kˣ) (h : e.aMap K a = some b) :
    e.aMap L (mapPoint φ a) = some (mapPoint φ b) := by
  cases e with
  | mutate k hk =>
    simp only [ClusterStep.aMap] at h ⊢
    split_ifs at h with ha
    have hv : ((s.toSeed.aPlus k (Seed.integral_row hk) fun j => (mapPoint φ a (s.quasidualBasis j)).toMul : Lˣ) : L) +
        ((s.toSeed.aMinus k (Seed.integral_row hk) fun j => (mapPoint φ a (s.quasidualBasis j)).toMul : Lˣ) : L) =
        φ (((s.toSeed.aPlus k (Seed.integral_row hk) fun j => (a (s.quasidualBasis j)).toMul : Kˣ) : K) +
          ((s.toSeed.aMinus k (Seed.integral_row hk) fun j => (a (s.quasidualBasis j)).toMul : Kˣ) : K)) := by
      rw [aPlus_mapPoint φ s k hk, aMinus_mapPoint φ s k hk, map_add]
      rfl
    have ha' : IsUnit
        (((s.toSeed.aPlus k (Seed.integral_row hk) fun j => (mapPoint φ a (s.quasidualBasis j)).toMul : Lˣ) : L) +
        ((s.toSeed.aMinus k (Seed.integral_row hk) fun j => (mapPoint φ a (s.quasidualBasis j)).toMul : Lˣ) : L)) := by
      rw [hv]
      exact ha.map φ
    rw [dif_pos ha']
    cases h
    congr 1
    refine AddMonoidHom.ext <| LinearMap.congr_fun
      (f := (s.aMutation k hk (mapPoint φ a) ha').toIntLinearMap)
      (g := (mapPoint φ (s.aMutation k hk a ha)).toIntLinearMap)
      ((s.mutate k hk).quasidualBasis.ext fun i => ?_)
    apply Additive.toMul.injective
    have hu : ∀ q : IsUnit
        (((s.toSeed.aPlus k (Seed.integral_row hk) fun j => (mapPoint φ a (s.quasidualBasis j)).toMul : Lˣ) : L) +
        ((s.toSeed.aMinus k (Seed.integral_row hk) fun j => (mapPoint φ a (s.quasidualBasis j)).toMul : Lˣ) : L)),
        q.unit = Units.map φ.toMonoidHom ha.unit := fun q => by
      apply Units.ext
      rw [IsUnit.unit_spec, Units.coe_map, IsUnit.unit_spec, hv]
      rfl
    simp only [LatticeSeed.aMutation, AddMonoidHom.coe_toIntLinearMap,
      LinearMap.toAddMonoidHom_coe, Module.Basis.constr_basis, toMul_ofMul, mapPoint,
      AddMonoidHom.comp_apply, MonoidHom.toAdditive_apply_apply]
    split_ifs <;> simp only [map_mul, map_inv]
    exact congrArg _ (hu _)
  | iso f =>
    simp only [ClusterStep.aMap, Option.some.injEq] at h ⊢
    subst h
    rfl

theorem aGeneric_eq_pointOf (s : LatticeSeed I Λ) :
    s.aGeneric = s.aPoint (RingHom.id _) :=
  rfl

theorem aGeneric_apply (s : LatticeSeed I Λ) (w : s.quasidualLattice) :
    ((s.aGeneric w).toMul : (torusScheme ℚ s.aPositive.Λ).functionField) =
      algebraMap (AddMonoidAlgebra ℚ s.aPositive.Λ) (torusScheme ℚ s.aPositive.Λ).functionField
        (AddMonoidAlgebra.single w (1 : ℚ)) :=
  rfl

theorem aGeneric_isUnit (s : LatticeSeed I Λ) (k : I) (hk : k ∉ s.frozen) :
    IsUnit (((s.toSeed.aPlus k (Seed.integral_row hk) fun j => (s.aGeneric (s.quasidualBasis j)).toMul :
      ((torusScheme ℚ s.aPositive.Λ).functionField)ˣ) :
        (torusScheme ℚ s.aPositive.Λ).functionField) +
      ((s.toSeed.aMinus k (Seed.integral_row hk) fun j => (s.aGeneric (s.quasidualBasis j)).toMul :
      ((torusScheme ℚ s.aPositive.Λ).functionField)ˣ) :
        (torusScheme ℚ s.aPositive.Λ).functionField)) := by
  have hX : algebraMap (AddMonoidAlgebra ℚ s.aPositive.Λ)
      (torusScheme ℚ s.aPositive.Λ).functionField (AddMonoidAlgebra.single
        (s.quasidualBasis.equivFun.symm fun j => s.toSeed.exchangeExponent k (Seed.integral_row hk) j) (1 : ℚ)) =
      ((∏ j, (s.aGeneric (s.quasidualBasis j)).toMul ^ s.toSeed.exchangeExponent k (Seed.integral_row hk) j :
        ((torusScheme ℚ s.aPositive.Λ).functionField)ˣ) :
          (torusScheme ℚ s.aPositive.Λ).functionField) := by
    rw [← aGeneric_apply, Basis.equivFun_symm_apply, map_sum, toMul_sum]
    simp only [map_zsmul, toMul_zsmul]
  have hPQ : (s.toSeed.aMinus k (Seed.integral_row hk) fun j => (s.aGeneric (s.quasidualBasis j)).toMul) *
      (∏ j, (s.aGeneric (s.quasidualBasis j)).toMul ^ s.toSeed.exchangeExponent k (Seed.integral_row hk) j) =
      s.toSeed.aPlus k (Seed.integral_row hk) fun j => (s.aGeneric (s.quasidualBasis j)).toMul := by
    simp only [Seed.aPlus, Seed.aMinus]
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [← zpow_natCast, ← zpow_add, ← zpow_natCast]
    congr 1
    omega
  have hg : (1 : (torusScheme ℚ s.aPositive.Λ).functionField) +
      algebraMap (AddMonoidAlgebra ℚ s.aPositive.Λ) (torusScheme ℚ s.aPositive.Λ).functionField
        (AddMonoidAlgebra.single
          (s.quasidualBasis.equivFun.symm fun j => s.toSeed.exchangeExponent k (Seed.integral_row hk) j) (1 : ℚ)) ≠
        0 := by
    rw [← map_one (algebraMap (AddMonoidAlgebra ℚ s.aPositive.Λ) _), ← map_add]
    exact (map_ne_zero_iff _ (IsFractionRing.injective _ _)).2
      (latticeTorus.elementaryFactor_ne_zero _)
  rw [isUnit_iff_ne_zero, ← hPQ, Units.val_mul, ← hX, add_comm, ← mul_one_add]
  exact mul_ne_zero (Units.ne_zero _) hg

theorem quasidualMutationEquiv_basis (s : LatticeSeed I Λ) (k : I) (hk : k ∉ s.frozen) (i : I) :
    s.quasidualMutationEquiv k hk ((s.mutate k hk).quasidualBasis i) = if i = k then
      -s.quasidualBasis k + ∑ j, (-s.toSeed.exchangeExponent k (Seed.integral_row hk) j).toNat • s.quasidualBasis j
      else s.quasidualBasis i := by
  simp only [quasidualMutationEquiv, LinearEquiv.trans_apply, Basis.equiv_apply, Equiv.refl_apply]
  exact s.quasidualBasis.constr_basis ℤ (fun i => if i = k then -s.quasidualBasis k +
    ∑ j, (-s.toSeed.exchangeExponent k (Seed.integral_row hk) j).toNat • s.quasidualBasis j else s.quasidualBasis i) i

theorem coord_exchangeSum (s : LatticeSeed I Λ) (k : I) (hk : k ∉ s.frozen) :
    s.quasidualBasis.coord k
      (∑ j, (-s.toSeed.exchangeExponent k (Seed.integral_row hk) j).toNat • s.quasidualBasis j) = 0 := by
  rw [map_sum]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [map_nsmul, Basis.coord_apply, Basis.repr_self, Finsupp.single_apply]
  split_ifs with hj
  · rw [hj, exchangeExponent_self_eq_zero s k hk, neg_zero, Int.toNat_zero, zero_nsmul]
  · exact nsmul_zero _

theorem aMutationIso_pullback_single (s : LatticeSeed I Λ) (k : I) (hk : k ∉ s.frozen)
    (w : (s.mutate k hk).quasidualLattice) :
    (s.aMutationIso k hk).pullback (algebraMap (AddMonoidAlgebra ℚ (s.mutate k hk).aPositive.Λ)
      (torusScheme ℚ (s.mutate k hk).aPositive.Λ).functionField
      (AddMonoidAlgebra.single w (1 : ℚ))) =
    algebraMap (AddMonoidAlgebra ℚ s.aPositive.Λ) (torusScheme ℚ s.aPositive.Λ).functionField
      (AddMonoidAlgebra.single (s.quasidualMutationEquiv k hk w) (1 : ℚ)) *
    (1 + algebraMap (AddMonoidAlgebra ℚ s.aPositive.Λ) (torusScheme ℚ s.aPositive.Λ).functionField
      (AddMonoidAlgebra.single
        (s.quasidualBasis.equivFun.symm fun j => s.toSeed.exchangeExponent k (Seed.integral_row hk) j) (1 : ℚ))) ^
      (-(s.quasidualBasis.coord k (s.quasidualMutationEquiv k hk w))) := by
  have hnA : -(s.quasidualBasis.coord k
      (s.quasidualBasis.equivFun.symm fun j => s.toSeed.exchangeExponent k (Seed.integral_row hk) j)) = 0 := by
    rw [Basis.coord_apply, ← Basis.equivFun_apply, LinearEquiv.apply_symm_apply,
      exchangeExponent_self_eq_zero s k hk, neg_zero]
  have h := (latticeTorus.elementaryPullback_algebraMap (Λ := s.aPositive.Λ)
    (m := s.quasidualBasis.equivFun.symm fun j => s.toSeed.exchangeExponent k (Seed.integral_row hk) j)
    (n := -(s.quasidualBasis.coord k).toAddMonoidHom) hnA
    (AddMonoidAlgebra.single (s.quasidualMutationEquiv k hk w) (1 : ℚ))).1
  erw [latticeTorus.algebraMap_elementaryLocHom] at h
  rw [map_add, map_one] at h
  have h1 := latticeTorus.monomialPullback_algebraMap (Λ₁ := s.aPositive.Λ)
    (Λ₂ := (s.mutate k hk).aPositive.Λ) (s.quasidualMutationEquiv k hk).toAddEquiv
    (AddMonoidAlgebra.single w (1 : ℚ))
  replace h1 := h1.trans (congrArg (algebraMap (AddMonoidAlgebra ℚ s.aPositive.Λ) _)
    (AddMonoidAlgebra.domCongr_single (R := ℚ) (A := ℚ) _ _ _))
  exact (congrArg (⇑(latticeTorus.elementaryPullback (Λ := s.aPositive.Λ)
    (m := s.quasidualBasis.equivFun.symm fun j => s.toSeed.exchangeExponent k (Seed.integral_row hk) j)
    (n := -(s.quasidualBasis.coord k).toAddMonoidHom) hnA)) h1).trans h

theorem aMutationIso_pullback_basis (s : LatticeSeed I Λ) (k : I) (hk : k ∉ s.frozen)
    (ha : IsUnit (((s.toSeed.aPlus k (Seed.integral_row hk) fun j => (s.aGeneric (s.quasidualBasis j)).toMul :
      ((torusScheme ℚ s.aPositive.Λ).functionField)ˣ) :
        (torusScheme ℚ s.aPositive.Λ).functionField) +
      ((s.toSeed.aMinus k (Seed.integral_row hk) fun j => (s.aGeneric (s.quasidualBasis j)).toMul :
      ((torusScheme ℚ s.aPositive.Λ).functionField)ˣ) :
        (torusScheme ℚ s.aPositive.Λ).functionField))) (i : I) :
    (s.aMutationIso k hk).pullback (algebraMap (AddMonoidAlgebra ℚ (s.mutate k hk).aPositive.Λ)
      (torusScheme ℚ (s.mutate k hk).aPositive.Λ).functionField
      (AddMonoidAlgebra.single ((s.mutate k hk).quasidualBasis i) (1 : ℚ))) =
      ((s.aMutation k hk s.aGeneric ha ((s.mutate k hk).quasidualBasis i)).toMul :
        (torusScheme ℚ s.aPositive.Λ).functionField) := by
  rw [aMutationIso_pullback_single, quasidualMutationEquiv_basis]
  simp only [LatticeSeed.aMutation, LinearMap.toAddMonoidHom_coe, Basis.constr_basis, toMul_ofMul]
  by_cases hi : i = k
  · rw [if_pos hi, if_pos hi, map_add, map_neg, coord_exchangeSum s k hk, Basis.coord_apply,
      Basis.repr_self, Finsupp.single_eq_same, add_zero, neg_neg, zpow_one]
    have hX1 : algebraMap (AddMonoidAlgebra ℚ s.aPositive.Λ)
        (torusScheme ℚ s.aPositive.Λ).functionField (AddMonoidAlgebra.single (-s.quasidualBasis k +
          ∑ j, (-s.toSeed.exchangeExponent k (Seed.integral_row hk) j).toNat • s.quasidualBasis j) (1 : ℚ)) =
        (((s.aGeneric (s.quasidualBasis k)).toMul⁻¹ :
          ((torusScheme ℚ s.aPositive.Λ).functionField)ˣ) :
            (torusScheme ℚ s.aPositive.Λ).functionField) *
        ((∏ j, (s.aGeneric (s.quasidualBasis j)).toMul ^
          (-s.toSeed.exchangeExponent k (Seed.integral_row hk) j).toNat :
            ((torusScheme ℚ s.aPositive.Λ).functionField)ˣ) :
              (torusScheme ℚ s.aPositive.Λ).functionField) := by
      rw [← aGeneric_apply, map_add, map_neg, map_sum, toMul_add, toMul_neg, toMul_sum,
        Units.val_mul]
      simp only [map_nsmul, toMul_nsmul]
    have hX2 : algebraMap (AddMonoidAlgebra ℚ s.aPositive.Λ)
        (torusScheme ℚ s.aPositive.Λ).functionField (AddMonoidAlgebra.single
          (s.quasidualBasis.equivFun.symm fun j => s.toSeed.exchangeExponent k (Seed.integral_row hk) j) (1 : ℚ)) =
        ((∏ j, (s.aGeneric (s.quasidualBasis j)).toMul ^ s.toSeed.exchangeExponent k (Seed.integral_row hk) j :
          ((torusScheme ℚ s.aPositive.Λ).functionField)ˣ) :
            (torusScheme ℚ s.aPositive.Λ).functionField) := by
      rw [← aGeneric_apply, Basis.equivFun_symm_apply, map_sum, toMul_sum]
      simp only [map_zsmul, toMul_zsmul]
    have hPQ : (∏ j, (s.aGeneric (s.quasidualBasis j)).toMul ^
        (-s.toSeed.exchangeExponent k (Seed.integral_row hk) j).toNat) *
        (∏ j, (s.aGeneric (s.quasidualBasis j)).toMul ^ s.toSeed.exchangeExponent k (Seed.integral_row hk) j) =
        s.toSeed.aPlus k (Seed.integral_row hk) fun j => (s.aGeneric (s.quasidualBasis j)).toMul := by
      simp only [Seed.aPlus]
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j _ => ?_
      rw [← zpow_natCast, ← zpow_add, ← zpow_natCast]
      congr 1
      omega
    rw [hX1, hX2, Units.val_mul, IsUnit.unit_spec, ← hPQ, Units.val_mul]
    simp only [Seed.aMinus]
    ring
  · rw [if_neg hi, if_neg hi, Basis.coord_apply, Basis.repr_self, Finsupp.single_apply, if_neg hi,
      neg_zero, zpow_zero, mul_one, aGeneric_apply]

theorem ClusterStep.aMap_aGeneric {s t : LatticeSeed I Λ} (e : s.ClusterStep t) :
    e.aMap _ s.aGeneric = some (t.aPoint e.aIso.pullback.toRingHom) := by
  cases e with
  | mutate k hk =>
    refine (dif_pos (aGeneric_isUnit s k hk)).trans (congrArg some ?_)
    refine AddMonoidHom.ext <| LinearMap.congr_fun
      (f := (s.aMutation k hk s.aGeneric (aGeneric_isUnit s k hk)).toIntLinearMap)
      (g := ((s.mutate k hk).aPoint
        (ClusterStep.mutate k hk).aIso.pullback.toRingHom).toIntLinearMap)
      ((s.mutate k hk).quasidualBasis.ext fun i => ?_)
    apply Additive.toMul.injective
    apply Units.ext
    exact (aMutationIso_pullback_basis s k hk (aGeneric_isUnit s k hk) i).symm
  | iso e =>
    refine congrArg some (AddMonoidHom.ext fun w => ?_)
    apply Additive.toMul.injective
    apply Units.ext
    have h := latticeTorus.monomialPullback_algebraMap (Λ₁ := s.aPositive.Λ)
      (Λ₂ := t.aPositive.Λ) (t.quasidualBasis.equiv s.quasidualBasis e.σ.symm).toAddEquiv
      (AddMonoidAlgebra.single w (1 : ℚ))
    replace h := h.trans (congrArg (algebraMap (AddMonoidAlgebra ℚ s.aPositive.Λ) _)
      (AddMonoidAlgebra.domCongr_single (R := ℚ) (A := ℚ) _ _ _))
    exact h.symm

theorem ClusterStep.aMap_pointOf {s t : LatticeSeed I Λ} (e : s.ClusterStep t) {L : Type*}
    [CommRing L] (φ : (torusScheme ℚ s.aPositive.Λ).functionField →+* L) :
    e.aMap L (s.aPoint φ) =
      some (t.aPoint (φ.comp e.aIso.pullback.toRingHom)) :=
  e.aMap_mapPoint φ s.aGeneric _ e.aMap_aGeneric


def aStep : LatticeSeed I Λ ⥤q PositiveTorus.Birational where
  obj s := (s.aPositive : PositiveTorus)
  map e := ClusterStep.aIso e

def aFree : Quiver.FreeGroupoid (LatticeSeed I Λ) ⥤ PositiveTorus.Birational :=
  Quiver.FreeGroupoid.lift aStep

abbrev ClusterTransformation.aPathIso {s t : LatticeSeed I Λ} (c : s.ClusterTransformation t) :
    PositiveBirationalIso s.aPositive t.aPositive :=
  aFree.map (composePath ((Quiver.FreeGroupoid.of _).mapPath c))

theorem aPathIso_nil (s : LatticeSeed I Λ) :
    (ClusterTransformation.aPathIso (Quiver.Path.nil : s.ClusterTransformation s)).pullback =
      RingEquiv.refl _ :=
  congrArg PositiveBirationalIso.pullback (lift_map_nil aStep s)

theorem aPathIso_cons {s t u : LatticeSeed I Λ} (c : s.ClusterTransformation t)
    (e : t.ClusterStep u) :
    (ClusterTransformation.aPathIso (c.cons e)).pullback =
      e.aIso.pullback.trans c.aPathIso.pullback :=
  congrArg PositiveBirationalIso.pullback (lift_map_cons aStep c e)

theorem ClusterTransformation.toriMap_snd_pointOf {s : LatticeSeed I Λ} {L : Type*} [CommRing L]
    (φ : (torusScheme ℚ s.aPositive.Λ).functionField →+* L) :
    {t : LatticeSeed I Λ} → (c : s.ClusterTransformation t) →
    (c.toriMap L).2 (s.aPoint φ) =
      some (t.aPoint (φ.comp c.aPathIso.pullback.toRingHom))
  | _, .nil => by
    rw [aPathIso_nil]
    rfl
  | _, .cons c e => by
    rw [ClusterTransformation.toriMap_cons_snd,
      ClusterTransformation.toriMap_snd_pointOf φ c, Option.bind_some]
    rw [e.aMap_pointOf, aPathIso_cons, comp_trans_toRingHom]

theorem aPathIso_eq_id {s : LatticeSeed I Λ} (c : s.ClusterTransformation s) (hc : c.IsTrivial) :
    aFree.map (composePath ((Quiver.FreeGroupoid.of _).mapPath c)) = 𝟙 _ := by
  have h := ((hc _).2 _ _ (c.toriMap_snd_pointOf (RingHom.id _))).symm
  refine PositiveBirationalIso.ext_character _ _ fun w => ?_
  exact (congrArg (fun y => ((y w).toMul : (torusScheme ℚ s.aPositive.Λ).functionField)) h).symm


theorem xFree_respects (x y : Quiver.FreeGroupoid (LatticeSeed I Λ)) (f₁ f₂ : x ⟶ y)
    (hr : TrivialHomRel f₁ f₂) : xFree.map f₁ = xFree.map f₂ := by
  obtain ⟨c, hc⟩ := hr
  rw [xPathIso_eq_id c hc, CategoryTheory.Functor.map_id]

theorem aFree_respects (x y : Quiver.FreeGroupoid (LatticeSeed I Λ)) (f₁ f₂ : x ⟶ y)
    (hr : TrivialHomRel f₁ f₂) : aFree.map f₁ = aFree.map f₂ := by
  obtain ⟨c, hc⟩ := hr
  rw [aPathIso_eq_id c hc, CategoryTheory.Functor.map_id]

def xOnG : ClusterModularGroupoid I Λ ⥤ PositiveTorus.Birational :=
  CategoryTheory.Quotient.lift _ xFree xFree_respects

def aOnG : ClusterModularGroupoid I Λ ⥤ PositiveTorus.Birational :=
  CategoryTheory.Quotient.lift _ aFree aFree_respects

theorem xOnG_map {s t : LatticeSeed I Λ} (c : s.ClusterTransformation t) :
    xOnG.map ((CategoryTheory.Quotient.functor _).map
      (composePath ((Quiver.FreeGroupoid.of _).mapPath c))) = c.xPathIso :=
  rfl

theorem aOnG_map {s t : LatticeSeed I Λ} (c : s.ClusterTransformation t) :
    aOnG.map ((CategoryTheory.Quotient.functor _).map
      (composePath ((Quiver.FreeGroupoid.of _).mapPath c))) = c.aPathIso :=
  rfl

end ClusterEnsemble.LatticeSeed
