import Canon.Skein.Cluster.FockGoncharov.ClusterSpaces.Wellposed
import Canon.Skein.Cluster.FockGoncharov.EnsembleProjection
import Canon.Skein.Cluster.FockGoncharov.MonomialMap


noncomputable section

open CategoryTheory AlgebraicGeometry Module

namespace AlgebraicGeometry.PositiveTorus

open latticeTorus

theorem monomialMap_pullback_mul_zpow {H₁ H₂ : PositiveTorus} (φ : H₂.Λ →+ H₁.Λ)
    (f : H₂.positiveFunctions) (v m : H₂.Λ) (n : ℤ)
    (hf : (f : (torusScheme ℚ H₂.Λ).functionField) =
      algebraMap (AddMonoidAlgebra ℚ H₂.Λ) _ (AddMonoidAlgebra.single v 1) *
        (1 + algebraMap (AddMonoidAlgebra ℚ H₂.Λ) _ (AddMonoidAlgebra.single m 1)) ^ n) :
    ((monomialMap φ).pullback f : (torusScheme ℚ H₁.Λ).functionField) =
      algebraMap (AddMonoidAlgebra ℚ H₁.Λ) _ (AddMonoidAlgebra.single (φ v) 1) *
        (1 + algebraMap (AddMonoidAlgebra ℚ H₁.Λ) _ (AddMonoidAlgebra.single (φ m) 1)) ^ n := by
  classical
  change monomialPositivePullback φ f = _
  let ι := algebraMap (AddMonoidAlgebra ℚ H₂.Λ) (torusScheme ℚ H₂.Λ).functionField
  have hb1 (w : H₂.Λ) : 0 ≤ (1 + AddMonoidAlgebra.single m (1 : ℚ)).coeff w := by
    rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, AddMonoidAlgebra.one_def]
    exact add_nonneg (coeff_single_nonneg 0 zero_le_one w) (coeff_single_nonneg m zero_le_one w)
  have hbj (j : ℕ) (w : H₂.Λ) : 0 ≤ ((1 + AddMonoidAlgebra.single m (1 : ℚ)) ^ j).coeff w := by
    induction j generalizing w with
    | zero =>
      rw [pow_zero, AddMonoidAlgebra.one_def]
      exact coeff_single_nonneg 0 zero_le_one w
    | succ j ih =>
      rw [pow_succ]
      exact coeff_mul_nonneg_of_nonneg ih hb1 w
  have hX : (1 + algebraMap (AddMonoidAlgebra ℚ H₂.Λ) (torusScheme ℚ H₂.Λ).functionField
      (AddMonoidAlgebra.single m 1)) ≠ 0 := by
    rw [← map_one (algebraMap (AddMonoidAlgebra ℚ H₂.Λ) _), ← map_add]
    exact (map_ne_zero_iff _ (IsFractionRing.injective _ _)).2 (elementaryFactor_ne_zero _)
  have hρ (w : H₂.Λ) : monomialRingHom φ (AddMonoidAlgebra.single w 1) =
      algebraMap (AddMonoidAlgebra ℚ H₁.Λ) _ (AddMonoidAlgebra.single (φ w) 1) := by
    rw [monomialRingHom_apply, AddMonoidAlgebra.mapDomain_single]
  cases n with
  | ofNat j =>
    have hrep : (f : (torusScheme ℚ H₂.Λ).functionField) * ι 1 =
        ι (AddMonoidAlgebra.single v 1 * (1 + AddMonoidAlgebra.single m 1) ^ j) := by
      rw [map_one, mul_one, hf, map_mul, map_pow, map_add, map_one, Int.ofNat_eq_natCast,
        zpow_natCast]
    have h1 (w : H₂.Λ) : 0 ≤ (1 : AddMonoidAlgebra ℚ H₂.Λ).coeff w := by
      rw [AddMonoidAlgebra.one_def]
      exact coeff_single_nonneg 0 zero_le_one w
    rw [monomialPositivePullback_eq φ f one_ne_zero h1 hrep, map_one, div_one, map_mul, map_pow,
      map_add, map_one, hρ, hρ, Int.ofNat_eq_natCast, zpow_natCast]
  | negSucc j =>
    have hb0 : ((1 + AddMonoidAlgebra.single m (1 : ℚ)) ^ (j + 1)) ≠ 0 := by
      intro h0
      have h := congrArg (algebraMap (AddMonoidAlgebra ℚ H₂.Λ)
        (torusScheme ℚ H₂.Λ).functionField) h0
      rw [map_pow, map_add, map_one, map_zero] at h
      exact pow_ne_zero _ hX h
    have hrep : (f : (torusScheme ℚ H₂.Λ).functionField) *
        ι ((1 + AddMonoidAlgebra.single m 1) ^ (j + 1)) = ι (AddMonoidAlgebra.single v 1) := by
      rw [hf, map_pow, map_add, map_one, zpow_negSucc, mul_assoc, inv_mul_cancel₀
        (pow_ne_zero _ hX), mul_one]
    rw [monomialPositivePullback_eq φ f hb0 (hbj (j + 1)) hrep, map_pow, map_add, map_one, hρ, hρ,
      zpow_negSucc, div_eq_mul_inv]

end AlgebraicGeometry.PositiveTorus

namespace ClusterEnsemble.LatticeSeed

variable {I : Type} [Fintype I] [DecidableEq I] {Λ : Type} [AddCommGroup Λ]


theorem integralAll_of_mutate (s : LatticeSeed I Λ) (k : I) (hk : k ∉ s.frozen)
    (h : IntegralAll (s.mutate k hk)) : IntegralAll s := by
  intro i j
  obtain ⟨nik, hik⟩ := s.integral i k fun h => hk h.2
  obtain ⟨nkj, hkj⟩ := s.integral k j fun h => hk h.1
  have e1 : s.toSeed.ε i k = nik := hik
  have e2 : s.toSeed.ε k j = nkj := hkj
  obtain ⟨m, hm⟩ := h i j
  rw [mutate_ε] at hm
  split_ifs at hm with hij
  · exact ⟨-m, by push_cast; linarith⟩
  · rw [e1, e2] at hm
    refine ⟨m - max nik 0 * nkj - nik * max (-nkj) 0, ?_⟩
    push_cast
    linarith

theorem integralAll_mutate_iff (s : LatticeSeed I Λ) (k : I) (hk : k ∉ s.frozen) :
    IntegralAll (s.mutate k hk) ↔ IntegralAll s :=
  ⟨integralAll_of_mutate s k hk, integralAll_mutate s k hk⟩

omit [DecidableEq I] in
theorem integralAll_iso_iff {s t : LatticeSeed I Λ} (e : s.Iso t) :
    IntegralAll s ↔ IntegralAll t := by
  refine ⟨fun h i j => ?_, fun h i j => ?_⟩
  · obtain ⟨n, hn⟩ := h (e.σ.symm i) (e.σ.symm j)
    refine ⟨n, ?_⟩
    rw [← hn, ← iso_ε e, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  · obtain ⟨n, hn⟩ := h (e.σ i) (e.σ j)
    exact ⟨n, (iso_ε e i j).symm.trans hn⟩

theorem ClusterStep.integralAll_iff {s t : LatticeSeed I Λ} (e : s.ClusterStep t) :
    IntegralAll s ↔ IntegralAll t := by
  cases e with
  | mutate k hk => exact (integralAll_mutate_iff s k hk).symm
  | iso e => exact integralAll_iso_iff e

omit [DecidableEq I] in
theorem integralAll_of_frozen_eq_empty (s : LatticeSeed I Λ) (h : s.frozen = ∅) :
    IntegralAll s :=
  fun i j => s.integral i j fun hij => Set.notMem_empty i (h ▸ hij.1)


theorem xMutation_apply {K : Type*} [CommRing K] (s : LatticeSeed I Λ) (k : I)
    (hk : k ∉ s.frozen) (y : Λ →+ Additive Kˣ) (hy : IsUnit (1 + ((y (s.basis k)).toMul : K)))
    (v : Λ) :
    (s.xMutation k hk y hy v).toMul = (y v).toMul * hy.unit ^
      ((s.mutate k hk).basis.constr ℤ fun i => if i = k then (0 : ℤ) else -⌊s.toSeed.ε i k⌋) v := by
  let N : Λ →+ ℤ := ((s.mutate k hk).basis.constr ℤ fun i => if i = k then (0 : ℤ)
    else -⌊s.toSeed.ε i k⌋).toAddMonoidHom
  have hNb (i : I) : N ((s.mutate k hk).basis i) = if i = k then 0 else -⌊s.toSeed.ε i k⌋ :=
    (s.mutate k hk).basis.constr_basis ℤ (fun i => if i = k then (0 : ℤ)
      else -⌊s.toSeed.ε i k⌋) i
  have key (i : I) : (y + (zmultiplesHom _ (Additive.ofMul hy.unit)).comp N)
      ((s.mutate k hk).basis i) = s.xMutation k hk y hy ((s.mutate k hk).basis i) := by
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
  have hφ : (y + (zmultiplesHom _ (Additive.ofMul hy.unit)).comp N) v =
      s.xMutation k hk y hy v :=
    LinearMap.congr_fun ((s.mutate k hk).basis.ext
      (f₁ := (y + (zmultiplesHom _ (Additive.ofMul hy.unit)).comp N).toIntLinearMap)
      (f₂ := (s.xMutation k hk y hy).toIntLinearMap) key) v
  rw [← hφ, AddMonoidHom.add_apply, AddMonoidHom.comp_apply, zmultiplesHom_apply, toMul_add,
    toMul_zsmul, toMul_ofMul]
  rfl


def pMap (t : LatticeSeed I Λ) : PositiveMap t.aPositive t.xPositive :=
  PositiveTorus.monomialMap (H₁ := t.aPositive) (H₂ := t.xPositive) (pLattice t).toAddMonoidHom

theorem pMap_character (t : LatticeSeed I Λ) (v : Λ) :
    (pMap t).pullback (t.xPositive.character v) = t.aPositive.character (pLattice t v) :=
  PositiveTorus.monomialMap_character (H₁ := t.aPositive) (H₂ := t.xPositive)
    (pLattice t).toAddMonoidHom v

theorem comp_pullback {H₁ H₂ H₃ : PositiveTorus} (f : H₁ ⟶ H₂) (g : H₂ ⟶ H₃)
    (x : H₃.positiveFunctions) :
    PositiveMap.pullback (f ≫ g) x = PositiveMap.pullback f (PositiveMap.pullback g x) :=
  rfl

theorem toPos_map_pullback {H₁ H₂ : PositiveTorus} (f : PositiveBirationalIso H₁ H₂)
    (x : H₂.positiveFunctions) :
    ((PositiveMap.pullback (PositiveTorus.Birational.toPos.map (X := H₁) (Y := H₂) f) x :
      H₁.positiveFunctions) : (torusScheme ℚ H₁.Λ).functionField) =
      f.pullback (x : (torusScheme ℚ H₂.Λ).functionField) :=
  rfl

theorem character_val (H : PositiveTorus) (v : H.Λ) :
    (H.character v : (torusScheme ℚ H.Λ).functionField) =
      algebraMap (AddMonoidAlgebra ℚ H.Λ) _ (AddMonoidAlgebra.single v 1) :=
  rfl

theorem pPoint_aPoint_apply (t : LatticeSeed I Λ) {L : Type} [CommRing L]
    (φ : (torusScheme ℚ t.aPositive.Λ).functionField →+* L) (v : Λ) :
    ((pPoint L t (t.aPoint φ) v).toMul : L) =
      φ (algebraMap (AddMonoidAlgebra ℚ t.aPositive.Λ) _
        (AddMonoidAlgebra.single (pLattice t v) 1)) :=
  rfl

theorem pMap_pullback_xMutationIso (s : LatticeSeed I Λ) (k : I) (hk : k ∉ s.frozen)
    (hy : IsUnit (1 + ((pPoint _ s s.aGeneric (s.basis k)).toMul :
      (torusScheme ℚ s.aPositive.Λ).functionField))) (v : Λ) :
    ((pMap s).pullback ((PositiveTorus.Birational.toPos.map (s.xMutationIso k hk)).pullback
      ((s.mutate k hk).xPositive.character v)) : (torusScheme ℚ s.aPositive.Λ).functionField) =
      (s.xMutation k hk (pPoint _ s s.aGeneric) hy v).toMul := by
  have h1 := xMutation_apply s k hk (pPoint _ s s.aGeneric) hy v
  have h2 := PositiveTorus.monomialMap_pullback_mul_zpow (H₁ := s.aPositive) (H₂ := s.xPositive)
    (pLattice s).toAddMonoidHom
    ((PositiveTorus.Birational.toPos.map (s.xMutationIso k hk)).pullback
      ((s.mutate k hk).xPositive.character v)) v (s.basis k) _
    (xMutationIso_pullback_single s k hk v)
  have h3 := congrArg Units.val h1
  rw [Units.val_mul, Units.val_zpow_eq_zpow_val, IsUnit.unit_spec] at h3
  exact h2.trans h3.symm

theorem pSquare_mutate (s : LatticeSeed I Λ) (k : I) (hk : k ∉ s.frozen) (hs : IntegralAll s) :
    PositiveTorus.Birational.toPos.map (s.aMutationIso k hk) ≫ pMap (s.mutate k hk) =
      pMap s ≫ PositiveTorus.Birational.toPos.map (s.xMutationIso k hk) := by
  refine PositiveMap.ext_character _ _ fun v => Subtype.ext ?_
  have hP := pCommutesStep _ s _ (.mutate k hk) s.aGeneric _ hs
    (ClusterStep.mutate k hk).aMap_aGeneric
  have hy : IsUnit (1 + ((pPoint _ s s.aGeneric (s.basis k)).toMul :
      (torusScheme ℚ s.aPositive.Λ).functionField)) := by
    by_contra hn
    simp only [ClusterStep.xMap, dif_neg hn, reduceCtorEq] at hP
  simp only [ClusterStep.xMap, dif_pos hy, Option.some.injEq] at hP
  refine Eq.trans (congrArg (fun x : (s.mutate k hk).aPositive.positiveFunctions =>
    (s.aMutationIso k hk).pullback (x : (torusScheme ℚ (s.mutate k hk).aPositive.Λ).functionField))
    (pMap_character _ v)) (Eq.trans ?_ (pMap_pullback_xMutationIso s k hk hy v).symm)
  rw [hP]
  exact (pPoint_aPoint_apply (s.mutate k hk) (s.aMutationIso k hk).pullback.toRingHom v).symm

theorem pSquare_iso {s t : LatticeSeed I Λ} (e : s.Iso t) :
    PositiveTorus.Birational.toPos.map (ClusterStep.iso e).aIso ≫ pMap t =
      pMap s ≫ PositiveTorus.Birational.toPos.map (ClusterStep.iso e).xIso := by
  refine PositiveMap.ext_character _ _ fun v => Subtype.ext ?_
  have hx : (PositiveTorus.Birational.toPos.map (ClusterStep.iso e).xIso).pullback
      (t.xPositive.character v) = s.xPositive.character (t.basis.equiv s.basis e.σ.symm v) :=
    Subtype.ext <| (latticeTorus.monomialPullback_algebraMap (Λ₁ := s.xPositive.Λ)
      (Λ₂ := t.xPositive.Λ) (t.basis.equiv s.basis e.σ.symm).toAddEquiv
      (AddMonoidAlgebra.single v (1 : ℚ))).trans
      (congrArg (algebraMap (AddMonoidAlgebra ℚ s.xPositive.Λ) _)
        (AddMonoidAlgebra.domCongr_single (R := ℚ) (A := ℚ) _ _ _))
  have ha := (latticeTorus.monomialPullback_algebraMap (Λ₁ := s.aPositive.Λ)
    (Λ₂ := t.aPositive.Λ) (t.quasidualBasis.equiv s.quasidualBasis e.σ.symm).toAddEquiv
    (AddMonoidAlgebra.single (pLattice t v) (1 : ℚ))).trans
    (congrArg (algebraMap (AddMonoidAlgebra ℚ s.aPositive.Λ) _)
      (AddMonoidAlgebra.domCongr_single (R := ℚ) (A := ℚ) _ _ _))
  have hp : pLattice s (t.basis.equiv s.basis e.σ.symm v) =
      t.quasidualBasis.equiv s.quasidualBasis e.σ.symm (pLattice t v) :=
    LinearMap.congr_fun (pLattice_iso e) v
  refine Eq.trans (congrArg (fun x : t.aPositive.positiveFunctions =>
    (ClusterStep.iso e).aIso.pullback (x : (torusScheme ℚ t.aPositive.Λ).functionField))
    (pMap_character t v)) (ha.trans ?_)
  refine Eq.trans ?_ (congrArg Subtype.val (congrArg (pMap s).pullback hx)).symm
  rw [pMap_character, hp]
  rfl

theorem pSquare_step {s t : LatticeSeed I Λ} (e : s.ClusterStep t) (hs : IntegralAll s) :
    PositiveTorus.Birational.toPos.map e.aIso ≫ pMap t =
      pMap s ≫ PositiveTorus.Birational.toPos.map e.xIso := by
  cases e with
  | mutate k hk => exact pSquare_mutate s k hk hs
  | iso e => exact pSquare_iso e


theorem freeGroupoid_induction {V : Type*} [Quiver V]
    (P : ∀ {x y : Quiver.FreeGroupoid V}, (x ⟶ y) → Prop) (hid : ∀ x, P (𝟙 x))
    (hcomp : ∀ {x y z : Quiver.FreeGroupoid V} (f : x ⟶ y) (g : y ⟶ z), P f → P g → P (f ≫ g))
    (hof : ∀ {a b : V} (e : a ⟶ b), P ((Quiver.FreeGroupoid.of V).map e))
    (hinv : ∀ {a b : V} (e : a ⟶ b), P (Groupoid.inv ((Quiver.FreeGroupoid.of V).map e))) :
    ∀ {x y : Quiver.FreeGroupoid V} (f : x ⟶ y), P f := by
  refine CategoryTheory.Quotient.induction (C := Paths (Quiver.Symmetrify V))
    (r := Quiver.FreeGroupoid.redStep) (P := P) ?_
  intro x y p
  induction p using Paths.induction with
  | id =>
    rw [CategoryTheory.Functor.map_id]
    exact hid _
  | comp p q ih =>
    rw [CategoryTheory.Functor.map_comp]
    refine hcomp _ _ ih ?_
    rcases q with e | e
    · exact hof e
    · exact hinv e

abbrev seedOf (x : Quiver.FreeGroupoid (LatticeSeed I Λ)) : LatticeSeed I Λ :=
  x.as

def pHom (x : Quiver.FreeGroupoid (LatticeSeed I Λ)) :
    PositiveTorus.Birational.toPos.obj (aFree.obj x) ⟶
      PositiveTorus.Birational.toPos.obj (xFree.obj x) :=
  pMap (seedOf x)

def PSquare {x y : Quiver.FreeGroupoid (LatticeSeed I Λ)} (f : x ⟶ y) : Prop :=
  PositiveTorus.Birational.toPos.map (aFree.map f) ≫ pHom y =
    pHom x ≫ PositiveTorus.Birational.toPos.map (xFree.map f)

theorem pSquare_id (x : Quiver.FreeGroupoid (LatticeSeed I Λ)) : PSquare (𝟙 x) := by
  unfold PSquare
  rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id,
    CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, Category.id_comp,
    Category.comp_id]

theorem pSquare_comp {x y z : Quiver.FreeGroupoid (LatticeSeed I Λ)} {f : x ⟶ y} {g : y ⟶ z}
    (hf : PSquare f) (hg : PSquare g) : PSquare (f ≫ g) := by
  unfold PSquare at *
  rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp,
    CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp, Category.assoc, hg,
    ← Category.assoc, hf, Category.assoc]

theorem pSquare_inv {x y : Quiver.FreeGroupoid (LatticeSeed I Λ)} {f : x ⟶ y}
    (hf : PSquare f) : PSquare (Groupoid.inv f) := by
  unfold PSquare at *
  have ha : PositiveTorus.Birational.toPos.map (aFree.map (Groupoid.inv f)) ≫
      PositiveTorus.Birational.toPos.map (aFree.map f) = 𝟙 _ := by
    rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp,
      Groupoid.inv_comp, CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id]
  have hx : PositiveTorus.Birational.toPos.map (xFree.map f) ≫
      PositiveTorus.Birational.toPos.map (xFree.map (Groupoid.inv f)) = 𝟙 _ := by
    rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp,
      Groupoid.comp_inv, CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id]
  calc PositiveTorus.Birational.toPos.map (aFree.map (Groupoid.inv f)) ≫ pHom x
      = PositiveTorus.Birational.toPos.map (aFree.map (Groupoid.inv f)) ≫ pHom x ≫
          PositiveTorus.Birational.toPos.map (xFree.map f) ≫
          PositiveTorus.Birational.toPos.map (xFree.map (Groupoid.inv f)) := by
        rw [hx, Category.comp_id]
    _ = (PositiveTorus.Birational.toPos.map (aFree.map (Groupoid.inv f)) ≫
          PositiveTorus.Birational.toPos.map (aFree.map f)) ≫ pHom y ≫
          PositiveTorus.Birational.toPos.map (xFree.map (Groupoid.inv f)) := by
        rw [← Category.assoc (pHom x), ← hf, Category.assoc, Category.assoc]
    _ = pHom y ≫ PositiveTorus.Birational.toPos.map (xFree.map (Groupoid.inv f)) := by
        rw [ha, Category.id_comp]

theorem xFree_map_of {s t : LatticeSeed I Λ} (e : s ⟶ t) :
    xFree.map ((Quiver.FreeGroupoid.of _).map e) = ClusterStep.xIso e :=
  Category.id_comp _

theorem aFree_map_of {s t : LatticeSeed I Λ} (e : s ⟶ t) :
    aFree.map ((Quiver.FreeGroupoid.of _).map e) = ClusterStep.aIso e :=
  Category.id_comp _

theorem integralAll_pSquare :
    ∀ {x y : Quiver.FreeGroupoid (LatticeSeed I Λ)} (f : x ⟶ y),
      IntegralAll (seedOf x) → IntegralAll (seedOf y) ∧ PSquare f := by
  refine freeGroupoid_induction
    (P := fun {x y} f => IntegralAll (seedOf x) → IntegralAll (seedOf y) ∧ PSquare f)
    (fun x h => ⟨h, pSquare_id x⟩) (fun f g hf hg h => ?_) (fun e h => ?_) (fun e h => ?_)
  · exact ⟨(hg (hf h).1).1, pSquare_comp (hf h).2 (hg (hf h).1).2⟩
  · refine ⟨(ClusterStep.integralAll_iff e).1 h, ?_⟩
    exact (congrArg (fun a => PositiveTorus.Birational.toPos.map a ≫ pHom _) (aFree_map_of e)).trans
      ((pSquare_step e h).trans
        (congrArg (fun a => pHom _ ≫ PositiveTorus.Birational.toPos.map a) (xFree_map_of e)).symm)
  · have ha := (ClusterStep.integralAll_iff e).2 h
    refine ⟨ha, pSquare_inv ?_⟩
    exact (congrArg (fun a => PositiveTorus.Birational.toPos.map a ≫ pHom _) (aFree_map_of e)).trans
      ((pSquare_step e ha).trans
        (congrArg (fun a => pHom _ ≫ PositiveTorus.Birational.toPos.map a) (xFree_map_of e)).symm)


theorem integralAll_pSquare_onG :
    ∀ {x y : ClusterModularGroupoid I Λ} (g : x ⟶ y), IntegralAll (seedOf x.as) →
      IntegralAll (seedOf y.as) ∧
        PositiveTorus.Birational.toPos.map (aOnG.map g) ≫ pHom y.as =
          pHom x.as ≫ PositiveTorus.Birational.toPos.map (xOnG.map g) :=
  CategoryTheory.Quotient.induction (C := Quiver.FreeGroupoid (LatticeSeed I Λ))
    (r := TrivialHomRel) (P := fun {x y} g => IntegralAll (seedOf x.as) →
      IntegralAll (seedOf y.as) ∧
        PositiveTorus.Birational.toPos.map (aOnG.map g) ≫ pHom y.as =
          pHom x.as ≫ PositiveTorus.Birational.toPos.map (xOnG.map g))
    fun f => integralAll_pSquare f

abbrev seedAt {s : LatticeSeed I Λ} (t : ClusterModularGroupoid.Component s) : LatticeSeed I Λ :=
  t.obj.as.as

theorem integralAll_seedAt {s : LatticeSeed I Λ} (h : IntegralAll s)
    (t : ClusterModularGroupoid.Component s) : IntegralAll (seedAt t) :=
  (isPreconnected_induction (fun t : ClusterModularGroupoid.Component s => IntegralAll (seedAt t))
    (fun f ht => (integralAll_pSquare_onG ((ObjectProperty.ι _).map f) ht).1)
    (fun f ht => (integralAll_pSquare_onG (Groupoid.inv ((ObjectProperty.ι _).map f)) ht).1)
    (j₀ := ⟨⟨⟨s⟩⟩, rfl⟩) h t).elim id

end ClusterEnsemble.LatticeSeed
