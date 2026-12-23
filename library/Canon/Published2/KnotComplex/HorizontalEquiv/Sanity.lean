/-
Tests of the complex `C{j ≥ s}` of the surgery formulas.
-/
import Canon.Lemmas.FurtherTheory.KnotFloer.OneGenerator
import Canon.Published2.KnotComplex.HorizontalEquiv

/-!
# Tests

The map `hₛ` is the projection onto `C{j ≥ s}`, followed by the identification with `C{j ≥ 0}` and
by the flip equivalence.  For `s` at most the Alexander gradings, and for no other `s`, the
projection is the identity, and then `hₛ` is a chain homotopy equivalence, so an isomorphism on
homology.  For the unknot it is one for `s ≤ 0` only.
-/

namespace Published2.KnotComplex.HorizontalTests

open Finsupp KnotFloer

variable {G : Type*}

/-! ### The identification of `C{j ≥ s}` with `C{j ≥ 0}` -/

/-- The basis element `[x, a]` goes to `[x, a - s]`. -/
theorem shiftIso_single (C : KnotFloer.KnotComplex G) (s : ℤ) (p : (jComplex C s).basis)
    (q : (bComplex' C).basis) (h : q.1 = (p.1.1, p.1.2 - s)) :
    (shiftIso C s).1 (single p 1) = single q 1 := by
  refine (Finsupp.domLCongr_single (R := ZMod 2) (shiftBasis C s) p 1).trans ?_
  rw [show q = shiftBasis C s p from Subtype.ext h]

/-- For `s` at most the Alexander gradings the complex `A⁺ₛ` is `C{j ≥ s}`, and for no other `s`. -/
theorem aComplex_eq_jComplex_iff (C : KnotFloer.KnotComplex G) (s : ℤ) :
    aComplex C s = jComplex C s ↔ ∀ x, s ≤ C.alexander x := by
  constructor
  · intro h x
    have hx : (x, 0) ∈ (aComplex C s).basis := le_max_left 0 (0 + C.alexander x - s)
    rw [h] at hx
    exact (show s ≤ 0 + C.alexander x from hx).trans_eq (zero_add _)
  · exact aComplex_eq_jComplex C

/-- The inverse of the identification is a chain map of `F₂[U]`-modules, of the opposite degree. -/
theorem isGradedChainMap_shiftIso_symm (C : KnotFloer.KnotComplex G) (s : ℤ) :
    IsGradedChainMap (bComplex' C) (jComplex C s) (2 * s) (shiftIso C s).1.symm.toLinearMap := by
  obtain ⟨h₁, h₂, -⟩ := (shiftIso C s).2
  refine ⟨LinearMap.ext fun x => ?_, LinearMap.ext fun x => ?_, fun q p hp => ?_⟩
  · obtain ⟨y, rfl⟩ := (shiftIso C s).1.surjective x
    have := LinearMap.congr_fun h₁ y
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at this ⊢
    rw [← this, LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply]
  · obtain ⟨y, rfl⟩ := (shiftIso C s).1.surjective x
    have := LinearMap.congr_fun h₂ y
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at this ⊢
    rw [← this, LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply]
  · have h : (shiftIso C s).1.symm (single q 1) = single ((shiftBasis C s).symm q) 1 :=
      Finsupp.domLCongr_single (R := ZMod 2) (shiftBasis C s).symm q 1
    rw [LinearEquiv.coe_coe, h] at hp
    rw [Finset.mem_singleton.1 (Finsupp.support_single_subset hp)]
    show C.maslov q.1.1 + 2 * (q.1.2 + s) = C.maslov q.1.1 + 2 * q.1.2 + 2 * s
    ring

/-! ### Chain homotopy equivalences -/

/-- The linear map `f` between complexes of `F₂[U]`-modules is a chain homotopy equivalence of
degree `c`: it is a chain map of this degree, and there is a chain map of the opposite degree back
whose two composites with it are chain homotopic to the identities. -/
def IsHomotopyEquivalence {α : Type*} (P Q : GradedUComplex α) (c : ℤ)
    (f : P.Chain →ₗ[ZMod 2] Q.Chain) : Prop :=
  IsGradedChainMap P Q c f ∧ ∃ f' : Q.Chain →ₗ[ZMod 2] P.Chain, IsGradedChainMap Q P (-c) f' ∧
    IsHomotopic Q Q 0 (f ∘ₗ f') LinearMap.id ∧ IsHomotopic P P 0 (f' ∘ₗ f) LinearMap.id

/-- The flip equivalence is a chain homotopy equivalence of degree zero from `C{j ≥ 0}` to
`C{i ≥ 0}`. -/
theorem isHomotopyEquivalence_of_isFlipEquivalence (C : KnotFloer.KnotComplex G)
    (e : (bComplex' C).Chain →ₗ[ZMod 2] (bComplex C).Chain) (he : IsFlipEquivalence C e) :
    IsHomotopyEquivalence (bComplex' C) (bComplex C) 0 e :=
  he.1

/-- The degree of a composite is the sum of the degrees. -/
theorem isHomogeneous_comp {P Q R : Type*} {dP : P → ℤ} {dQ : Q → ℤ} {dR : R → ℤ} {c d : ℤ}
    {f : (Q →₀ ZMod 2) →ₗ[ZMod 2] (R →₀ ZMod 2)} {g : (P →₀ ZMod 2) →ₗ[ZMod 2] (Q →₀ ZMod 2)}
    (hf : IsHomogeneous dQ dR d f) (hg : IsHomogeneous dP dQ c g) :
    IsHomogeneous dP dR (c + d) (f ∘ₗ g) := by
  classical
  intro p r hr
  rw [LinearMap.comp_apply, ← Finsupp.sum_single (g (single p 1)), map_finsuppSum] at hr
  obtain ⟨q, hq, hr⟩ := Finset.mem_biUnion.1 (Finsupp.support_sum hr)
  rw [← smul_single_one q, map_smul] at hr
  have := hf q r (Finsupp.support_smul hr)
  have := hg p q hq
  omega

/-- An isomorphism of complexes followed by a chain homotopy equivalence is one. -/
theorem IsHomotopyEquivalence.comp_iso {α : Type*} {P Q R : GradedUComplex α} {c : ℤ}
    {f : Q.Chain →ₗ[ZMod 2] R.Chain} (hf : IsHomotopyEquivalence Q R 0 f)
    {g : P.Chain ≃ₗ[ZMod 2] Q.Chain} (hg : IsGradedChainMap P Q (-c) g.toLinearMap)
    (hg' : IsGradedChainMap Q P c g.symm.toLinearMap) :
    IsHomotopyEquivalence P R (-c) (f ∘ₗ g.toLinearMap) := by
  obtain ⟨h₁, f', h₂, ⟨H, hH⟩, ⟨K, hKU, hKh, hK⟩⟩ := hf
  refine ⟨by simpa using h₁.comp hg, g.symm.toLinearMap ∘ₗ f', by simpa using hg'.comp h₂,
    ⟨H, hH.1, hH.2.1, ?_⟩, ⟨g.symm.toLinearMap ∘ₗ K ∘ₗ g.toLinearMap, ?_, fun p q hq => ?_, ?_⟩⟩
  · rw [← hH.2.2]
    ext
    simp
  · have e₁ (x : P.Chain) : g (P.U x) = Q.U (g x) := LinearMap.congr_fun hg.2.1 x
    have e₂ (x : Q.Chain) : g.symm (Q.U x) = P.U (g.symm x) := LinearMap.congr_fun hg'.2.1 x
    have e₃ (x : Q.Chain) : K (Q.U x) = Q.U (K x) := LinearMap.congr_fun hKU x
    exact LinearMap.ext fun x => by simp [e₁, e₂, e₃]
  · have := isHomogeneous_comp hg'.2.2 (isHomogeneous_comp hKh hg.2.2) p q hq
    omega
  · have e₁ (x : P.Chain) : g (P.differential x) = Q.differential (g x) :=
      LinearMap.congr_fun hg.1 x
    have e₂ (x : Q.Chain) : g.symm (Q.differential x) = P.differential (g.symm x) :=
      LinearMap.congr_fun hg'.1 x
    have e₃ (x : Q.Chain) : f' (f x) + x = K (Q.differential x) + Q.differential (K x) :=
      LinearMap.congr_fun hK x
    refine LinearMap.ext fun x => g.injective ?_
    simp [e₁, e₃, ← e₂]

/-- A chain homotopy equivalence is injective on homology. -/
theorem mem_range_of_isHomotopyEquivalence {α : Type*} {P Q : GradedUComplex α} {c : ℤ}
    {f : P.Chain →ₗ[ZMod 2] Q.Chain} (hf : IsHomotopyEquivalence P Q c f) {x : P.Chain}
    (hx : P.differential x = 0) (h : f x ∈ LinearMap.range Q.differential) :
    x ∈ LinearMap.range P.differential := by
  obtain ⟨-, f', h₁, -, K, -, -, hK⟩ := hf
  obtain ⟨y, hy⟩ := h
  have e₁ : f' (f x) + x = K (P.differential x) + P.differential (K x) := LinearMap.congr_fun hK x
  have e₂ : f' (Q.differential y) = P.differential (f' y) := LinearMap.congr_fun h₁.1 y
  rw [hx, map_zero, zero_add, ← hy, e₂] at e₁
  refine ⟨K x + f' y, ?_⟩
  rw [map_add, ← e₁, add_right_comm, ZModModule.add_self, zero_add]

/-- A chain homotopy equivalence is surjective on homology. -/
theorem exists_of_isHomotopyEquivalence {α : Type*} {P Q : GradedUComplex α} {c : ℤ}
    {f : P.Chain →ₗ[ZMod 2] Q.Chain} (hf : IsHomotopyEquivalence P Q c f) {y : Q.Chain}
    (hy : Q.differential y = 0) :
    ∃ x, P.differential x = 0 ∧ f x + y ∈ LinearMap.range Q.differential := by
  obtain ⟨-, f', h₁, ⟨H, -, -, hH⟩, -⟩ := hf
  have e₁ : f (f' y) + y = H (Q.differential y) + Q.differential (H y) := LinearMap.congr_fun hH y
  have e₂ : f' (Q.differential y) = P.differential (f' y) := LinearMap.congr_fun h₁.1 y
  rw [hy, map_zero] at e₁ e₂
  exact ⟨f' y, e₂.symm, H y, by rw [e₁, zero_add]⟩

/-! ### The map `hₛ` for small `s` -/

/-- The three steps of the map `hₛ`, for any flip equivalence. -/
theorem horizontalMap_eq_comp (C : KnotFloer.KnotComplex G) (s : ℤ) (e : FlipEquivalence C) :
    (horizontalMap C s e).1 = e.1 ∘ₗ (shiftIso C s).1.toLinearMap ∘ₗ
      projection LinearMap.id (aComplex C s).basis (jComplex C s).basis := by
  rw [shiftIso_comp_projection]
  rfl

/-- For small `s` the map `hₛ` is a chain homotopy equivalence. -/
theorem isHomotopyEquivalence_horizontalMap (C : KnotFloer.KnotComplex G) {s : ℤ}
    (hs : ∀ x, s ≤ C.alexander x) (e : FlipEquivalence C) :
    IsHomotopyEquivalence (aComplex C s) (bComplex C) (-(2 * s)) (horizontalMap C s e).1 := by
  have key : ∀ P : GradedUComplex (G × ℤ), P = jComplex C s →
      IsHomotopyEquivalence P (bComplex C) (-(2 * s)) (e.1 ∘ₗ (shiftIso C s).1.toLinearMap ∘ₗ
        projection LinearMap.id P.basis (jComplex C s).basis) := by
    rintro _ rfl
    have hid : projection LinearMap.id (jComplex C s).basis (jComplex C s).basis =
        LinearMap.id := by
      refine lhom_ext' fun p => LinearMap.ext_ring <| Finsupp.ext fun q => ?_
      exact (projection_apply_single _ _ _ p q).trans
        (single_apply_left Subtype.val_injective p q 1)
    rw [hid, LinearMap.comp_id]
    exact IsHomotopyEquivalence.comp_iso e.2.1 (shiftIso C s).2 (isGradedChainMap_shiftIso_symm C s)
  exact horizontalMap_eq_comp C s e ▸ key _ (aComplex_eq_jComplex C hs)

/-- The map takes the basis element `[x, a]` to the value of the flip equivalence at
`[x, a - s]`. -/
theorem horizontalMap_single (C : KnotFloer.KnotComplex G) {s : ℤ} (hs : ∀ x, s ≤ C.alexander x)
    (e : FlipEquivalence C) (p : (aComplex C s).basis) (q : (bComplex' C).basis)
    (h : q.1 = (p.1.1, p.1.2 - s)) :
    (horizontalMap C s e).1 (single p 1) = e.1 (single q 1) := by
  have hp : p.1 ∈ (jComplex C s).basis := aComplex_eq_jComplex C hs ▸ p.2
  have h₁ : projection LinearMap.id (aComplex C s).basis (jComplex C s).basis (single p 1) =
      single ⟨p.1, hp⟩ 1 := Finsupp.ext fun r =>
    (projection_apply_single _ _ _ p r).trans
      (single_apply_left Subtype.val_injective (⟨p.1, hp⟩ : (jComplex C s).basis) r 1)
  refine (LinearMap.congr_fun (horizontalMap_eq_comp C s e) (single p 1)).trans ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, h₁]
  exact congrArg e.1 (shiftIso_single C s ⟨p.1, hp⟩ q h)

/-- All sufficiently small `s` are at most the Alexander gradings. -/
theorem exists_forall_le_alexander (C : KnotFloer.KnotComplex G) :
    ∃ w : ℤ, ∀ s ≥ w, ∀ x, -s ≤ C.alexander x := by
  have := C.finite_generator
  obtain ⟨b, hb⟩ := (Set.finite_range C.alexander).bddBelow
  exact ⟨-b, fun s hs x => (neg_le.1 hs).trans (hb ⟨x, rfl⟩)⟩

/-! ### The unknot -/

section Unknot

variable [Unique G] {C : KnotFloer.KnotComplex G} (hδ : C.differential = 0) (hM : C.maslov = 0)
  (hA : C.alexander = 0) {s : ℤ}

include hδ hM hA

/-- For the unknot every chain homotopy equivalence of degree zero from `C{j ≥ 0}` to `C{i ≥ 0}` is
the canonical flip equivalence. -/
theorem isCanonicalFlip_of_unique {e : (bComplex' C).Chain →ₗ[ZMod 2] (bComplex C).Chain}
    (he : IsHomotopyEquivalence (bComplex' C) (bComplex C) 0 e) :
    FurtherNotions.KnotFloer.IsCanonicalFlip C e := by
  refine ⟨he, fun e' he' => ⟨0, by simp, fun p q hq => by simp at hq, ?_⟩, 0, ?_⟩
  · have h : e = e' := Finsupp.lhom_ext' fun p => LinearMap.ext_ring <| by
      have hp : p.1 ∈ (bComplex C).basis :=
        (FurtherTheory.SurgeryCone.mem_regionBasis_of_unique hA).2
          ((FurtherTheory.SurgeryCone.mem_regionBasis_of_unique hA).1 p.2 : (0 : ℤ) ≤ _)
      simp only [LinearMap.comp_apply, lsingle_apply]
      rw [Supplements.SurgeryCone.flip_single_of_isHomotopyEquiv hδ hM he p hp,
        Supplements.SurgeryCone.flip_single_of_isHomotopyEquiv hδ hM he' p hp]
    rw [h, LinearMap.comp_zero, LinearMap.zero_comp, add_zero]
    exact LinearMap.ext fun x => ZModModule.add_self (e' x)
  · have hd : (KnotFloer.hatComplex C).differential = 0 :=
      FurtherTheory.SurgeryCone.projection_infinityDifferential_of_unique hδ _ _
    let p : (KnotFloer.hatComplex C).basis := ⟨(default, 0), (rfl : (0 : ℤ) = 0)⟩
    have hp (q : (KnotFloer.hatComplex C).basis) : q = p :=
      Subtype.ext (Prod.ext (Subsingleton.elim _ _) (show q.1.2 = 0 from q.2))
    refine ⟨single p 1, ?_, LinearMap.congr_fun hd _, ?_, fun z _ => ?_⟩
    · rw [mem_supported]
      intro q _
      show C.maslov q.1.1 + 2 * q.1.2 = 0
      have h₁ : C.maslov q.1.1 = 0 := congrFun hM _
      have h₂ : q.1.2 = 0 := q.2
      omega
    · rintro ⟨x, hx⟩
      rw [hd, LinearMap.zero_apply] at hx
      exact one_ne_zero (single_eq_zero.1 hx.symm)
    · have hz : z = single p (z p) := Finsupp.ext fun q => by rw [hp q, single_eq_same]
      rcases (show ∀ c : ZMod 2, c = 0 ∨ c = 1 by decide) (z p) with h | h
      · rw [h, single_zero] at hz
        left
        rw [hz]
        exact zero_mem _
      · rw [h] at hz
        right
        rw [hz, sub_self]
        exact zero_mem _

/-- For the unknot `hₛ` takes `[x, a]` to `[x, a - s]`, for `s ≤ 0`. -/
theorem horizontalMap_single_of_unique (hs : ∀ x, s ≤ C.alexander x) (e : FlipEquivalence C)
    (p : (aComplex C s).basis) (q : (bComplex C).basis) (h : q.1 = (p.1.1, p.1.2 - s)) :
    (horizontalMap C s e).1 (single p 1) = single q 1 := by
  have hq : q.1 ∈ (bComplex' C).basis := by
    have : 0 ≤ q.1.2 := q.2
    show 0 ≤ q.1.2 + C.alexander q.1.1
    simpa [hA] using this
  exact (horizontalMap_single C hs e p ⟨q.1, hq⟩ h).trans
    (FurtherTheory.SurgeryCone.flip_single_of_unique hδ hM e ⟨q.1, hq⟩ q.2)

omit hM in
/-- For the unknot `hₛ` is a chain homotopy equivalence for `s ≤ 0` only: for positive `s` it takes
the class of `[x, 0]` to zero. -/
theorem isHomotopyEquivalence_iff_of_unique (e : FlipEquivalence C) :
    IsHomotopyEquivalence (aComplex C s) (bComplex C) (-(2 * s)) (horizontalMap C s e).1 ↔
      s ≤ 0 := by
  refine ⟨fun h => ?_, fun h =>
    isHomotopyEquivalence_horizontalMap C (fun x => by simpa [hA] using h) e⟩
  by_contra hs
  let p : (aComplex C s).basis := ⟨(default, 0), le_max_left 0 (0 + C.alexander default - s)⟩
  have h₀ : (horizontalMap C s e).1 (single p 1) = 0 := by
    rw [horizontalMap_eq_comp C s e, shiftIso_comp_projection, LinearMap.comp_apply]
    refine (congrArg e.1 (Finsupp.ext fun q => ?_)).trans (map_zero e.1)
    refine (projection_apply_single _ _ _ p q).trans ?_
    have h' : infinityShift G s (single p.1 1) = single (default, 0 - s) 1 := mapDomain_single
    rw [h']
    refine single_eq_of_ne fun e => hs ?_
    have hq : 0 ≤ q.1.2 + C.alexander q.1.1 := q.2
    rw [e, hA] at hq
    simpa using hq
  have hd : (aComplex C s).differential = 0 :=
    FurtherTheory.SurgeryCone.projection_infinityDifferential_of_unique hδ _ _
  obtain ⟨x, hx⟩ := mem_range_of_isHomotopyEquivalence h (x := single p 1)
    (LinearMap.congr_fun hd _)
    (h₀ ▸ zero_mem _)
  rw [hd, LinearMap.zero_apply] at hx
  exact one_ne_zero (single_eq_zero.1 hx.symm)

end Unknot

/-- The complex of the unknot, with one generator. -/
noncomputable def unknot : KnotFloer.KnotComplex Unit where
  differential := 0
  maslov := 0
  alexander := 0
  finite_generator := inferInstance
  differential_sq := by simp
  maslov_differential := by simp
  alexander_differential := by simp

/-- The identity is a chain homotopy equivalence. -/
theorem isHomotopyEquivalence_id {α : Type*} (P : GradedUComplex α) :
    IsHomotopyEquivalence P P 0 LinearMap.id := by
  have h : IsGradedChainMap P P 0 LinearMap.id :=
    ⟨rfl, rfl, fun p q hq => by
      rw [Finset.mem_singleton.1 (support_single_subset hq), add_zero]⟩
  have h' : IsHomotopic P P 0 (LinearMap.id ∘ₗ LinearMap.id) LinearMap.id :=
    ⟨0, by simp, fun p q hq => by simp at hq, LinearMap.ext fun x => by
      simp [ZModModule.add_self]⟩
  exact ⟨h, LinearMap.id, neg_zero (G := ℤ) ▸ h, h', h'⟩

/-- The unknot has a flip equivalence, so the map `hₛ` exists. -/
theorem hasFlipEquivalence_unknot : HasFlipEquivalence unknot := by
  have h : bComplex' unknot = bComplex unknot := region_congr unknot (Set.ext fun p => by
    simp [regionBasis, bRegion, bRegion', unknot])
  have key : ∀ P : GradedUComplex (Unit × ℤ), P = bComplex unknot →
      ∃ e : P.Chain →ₗ[ZMod 2] (bComplex unknot).Chain,
        IsHomotopyEquivalence P (bComplex unknot) 0 e := by
    rintro _ rfl
    exact ⟨_, isHomotopyEquivalence_id _⟩
  obtain ⟨e, he⟩ := key _ h
  exact ⟨e, isCanonicalFlip_of_unique rfl rfl rfl he⟩

end Published2.KnotComplex.HorizontalTests
