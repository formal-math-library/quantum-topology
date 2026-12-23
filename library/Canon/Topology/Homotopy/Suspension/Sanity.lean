import Canon.Topology.Homotopy.Suspension
import Canon.AlgebraicTopology.Spectrum.Diagram.Level
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.Homotopy.Contractible

universe u

open CategoryTheory unitInterval

namespace PointedTopCat.SuspensionSanity

/-- The based two-point discrete space `S⁰ = {false, true}`, based at `false`. -/
abbrev sphereZeroPt : PointedTopCat.{0} := of Bool false

/-- The reduced cone `CX` is contractible, for every based space `X`. -/
theorem contractibleSpace_reducedCone (X : PointedTopCat.{u}) :
    ContractibleSpace (reducedCone.obj X).right := by
  rw [contractible_iff_id_nullhomotopic]
  have hm : Continuous fun p : I × I ↦ p.1 * p.2 :=
    ((continuous_subtype_val.comp continuous_fst).mul
      (continuous_subtype_val.comp continuous_snd)).subtype_mk
      fun p ↦ unitInterval.mul_mem p.1.2 p.2.2
  let H : I × (reducedCone.obj X).right → (reducedCone.obj X).right := fun p ↦
    Quot.lift (fun q : X.right × I ↦ (Quot.mk _ (q.1, σ p.1 * q.2) : (reducedCone.obj X).right))
      (fun q q' hqq ↦ Quot.sound ⟨hqq.1.imp id (fun e ↦ by rw [e, mul_zero]),
        hqq.2.imp id (fun e ↦ by rw [e, mul_zero])⟩) p.2
  have hH : Continuous H := isQuotientMap_quot_mk.continuous_lift_prod_right
    (continuous_quot_mk.comp ((continuous_fst.comp continuous_snd).prodMk
      (hm.comp ((continuous_symm.comp continuous_fst).prodMk
        (continuous_snd.comp continuous_snd)))))
  refine ⟨(reducedCone.obj X).pt, ⟨
    { toFun := H
      continuous_toFun := hH
      map_zero_left := fun x ↦ ?_
      map_one_left := fun x ↦ ?_ }⟩⟩
  · induction x using Quot.ind with | mk q => ?_
    change (Quot.mk _ (q.1, σ 0 * q.2) : (reducedCone.obj X).right) = Quot.mk _ q
    rw [symm_zero, one_mul]
  · induction x using Quot.ind with | mk q => ?_
    change (Quot.mk _ (q.1, σ 1 * q.2) : (reducedCone.obj X).right) = Quot.mk _ (X.pt, 0)
    rw [symm_one, zero_mul]
    exact Quot.sound ⟨.inr rfl, .inr rfl⟩

/-- Non-instance: nothing of the base `X × {1}` is collapsed in `CX`: `X → CX`, `x ↦ [x, 1]`, is
injective (it fails if the wrong end, or both ends, of `X × I` were collapsed). -/
theorem reducedConeIncl_injective (X : PointedTopCat.{u}) :
    Function.Injective (reducedConeIncl.app X).right.hom := by
  classical
  intro x y h
  change (Quot.mk _ (x, 1) : (reducedCone.obj X).right) = Quot.mk _ (y, 1) at h
  have h10 : (1 : I) ≠ 0 := fun e ↦ by simpa using congrArg Subtype.val e
  let g : X.right × I → Option X.right := fun p ↦
    if ReducedConeCollapsed X.pt p then none else some p.1
  have e := congrArg (Quot.lift g fun p q hpq ↦ by simp only [hpq.1, ↓reduceIte, hpq.2, g]) h
  change g (x, 1) = g (y, 1) at e
  by_cases hx : x = X.pt <;> by_cases hy : y = X.pt
  · exact hx.trans hy.symm
  · simp only [ReducedConeCollapsed, hx, h10, or_false, ↓reduceIte, hy, or_self,
      reduceCtorEq, g] at e
  · simp only [ReducedConeCollapsed, hx, h10, or_self, ↓reduceIte, hy, or_false,
      reduceCtorEq, g] at e
  · simpa [g, ReducedConeCollapsed, hx, hy, h10] using e

/-- `SX = CX/X`: the base `X ⊂ CX` goes to the basepoint of `SX` under `CX → SX`. -/
theorem reducedConeToSuspension_incl (X : PointedTopCat.{u}) (x : X.right) :
    (reducedConeToSuspension.app X).right.hom ((reducedConeIncl.app X).right.hom x) =
      (suspension.obj X).pt :=
  Quot.sound ⟨.inr (.inr rfl), .inr (.inl rfl)⟩

/-- The component `CX → C'X`, `[x, t] ↦ [x, 1 - t]`, of the agreement of the two cones. -/
def reducedConeToCone (X : PointedTopCat.{u}) : reducedCone.obj X ⟶ cone.obj X :=
  have h : ∀ p : X.right × I, ReducedConeCollapsed X.pt p → p.1 = X.pt ∨ σ p.2 = 1 :=
    fun p hp ↦ hp.imp id fun e ↦ by rw [e, symm_zero]
  Under.homMk (TopCat.ofHom ⟨Quot.map (Prod.map id σ) fun _ _ hpq ↦ ⟨h _ hpq.1, h _ hpq.2⟩,
    continuous_quot_map _ (continuous_id.prodMap continuous_symm)⟩)
    (by ext ⟨⟩; exact Quot.sound ⟨.inl rfl, .inl rfl⟩)

/-- The component `C'X → CX`, `[x, t] ↦ [x, 1 - t]`, of the agreement of the two cones. -/
def coneToReducedCone (X : PointedTopCat.{u}) : cone.obj X ⟶ reducedCone.obj X :=
  have h : ∀ p : X.right × I, p.1 = X.pt ∨ p.2 = 1 → ReducedConeCollapsed X.pt (p.1, σ p.2) :=
    fun p hp ↦ hp.imp id fun e ↦ by rw [e, symm_one]
  Under.homMk (TopCat.ofHom ⟨Quot.map (Prod.map id σ) fun _ _ hpq ↦ ⟨h _ hpq.1, h _ hpq.2⟩,
    continuous_quot_map _ (continuous_id.prodMap continuous_symm)⟩)
    (by ext ⟨⟩; exact Quot.sound ⟨.inl rfl, .inl rfl⟩)

/-- The natural isomorphism `CX ≅ C'X`, `[x, t] ↦ [x, 1 - t]`, between Davis–Kirk's reduced cone
(`I` based at `0`) and Canon's `PointedTopCat.cone` (May's `C'X`, `I` based at `1`). -/
def reducedConeIsoCone : reducedCone.{u} ≅ cone :=
  NatIso.ofComponents
    (fun X ↦
      { hom := reducedConeToCone X
        inv := coneToReducedCone X
        hom_inv_id := by
          ext q
          induction q using Quot.ind with | mk p => ?_
          change (Quot.mk _ (p.1, σ (σ p.2)) : (reducedCone.obj X).right) = Quot.mk _ p
          rw [symm_symm]
        inv_hom_id := by
          ext q
          induction q using Quot.ind with | mk p => ?_
          change (Quot.mk _ (p.1, σ (σ p.2)) : (cone.obj X).right) = Quot.mk _ p
          rw [symm_symm] })
    fun _ ↦ by ext q; induction q using Quot.ind; rfl

/-- Agreement: Davis–Kirk's reduced cone `CX` (`I` based at `0`) and Canon's `PointedTopCat.cone`
(May's reversed cone `C'X`, `I` based at `1`) are naturally isomorphic by `[x, t] ↦ [x, 1 - t]`. -/
theorem exists_reducedCone_iso_cone :
    ∃ e : reducedCone.{u} ≅ cone, ∀ (X : PointedTopCat.{u}) (x : X.right) (t : I),
      (e.hom.app X).right.hom (Quot.mk _ (x, t) : (reducedCone.obj X).right) =
        (Quot.mk _ (x, σ t) : (cone.obj X).right) :=
  ⟨reducedConeIsoCone, fun _ _ _ ↦ rfl⟩

/-- Degenerate case: the reduced cone of a space with at most one point has at most one point. -/
theorem subsingleton_reducedCone (X : PointedTopCat.{u}) (h : Subsingleton X.right) :
    Subsingleton (reducedCone.obj X).right :=
  ⟨fun (a b : Quot fun p q : X.right × I ↦
      ReducedConeCollapsed X.pt p ∧ ReducedConeCollapsed X.pt q) ↦ by
      induction a using Quot.ind
      induction b using Quot.ind
      exact Quot.sound ⟨.inl (Subsingleton.elim _ _), .inl (Subsingleton.elim _ _)⟩⟩

/-- Agreement: the unit `s : X → ΩSX` of Canon's `Σ ⊣ Ω` is Davis–Kirk's `s(x)(t) = (t, x)` in the
cone coordinates of `SX = CX/X`. -/
theorem suspensionLoopAdjunction_unit_apply (X : PointedTopCat.{u}) (x : X.right) (t : I) :
    (show Path (suspension.obj X).pt (suspension.obj X).pt from
      (suspensionLoopAdjunction.unit.app X).right.hom x) t =
      (reducedConeToSuspension.app X).right.hom (Quot.mk _ (x, t)) := rfl

/-- Agreement: the looping map `ℓ : SΩX → X` (the counit of `Σ ⊣ Ω`) is Davis–Kirk's
`ℓ(t, α) = α(t)` in the cone coordinates of `SΩX = C(ΩX)/ΩX`. -/
theorem suspensionLoopAdjunction_counit_apply (X : PointedTopCat.{u}) (α : (loop.obj X).right)
    (t : I) :
    (suspensionLoopAdjunction.counit.app X).right.hom
        ((reducedConeToSuspension.app (loop.obj X)).right.hom (Quot.mk _ (α, t))) =
      (show Path X.pt X.pt from α) t := rfl

/-- Characterisation, on representatives: the adjoint of `ℓ ∘ f : SΩX → Y` is `Ωf : ΩX → ΩY`
(`ℓ_*` takes a map to the induced map on loop spaces). -/
theorem suspensionLoopAdjunction_homEquiv_counit_comp {X Y : PointedTopCat.{u}} (f : X ⟶ Y) :
    suspensionLoopAdjunction.homEquiv _ _ (suspensionLoopAdjunction.counit.app X ≫ f) =
      loop.map f := by
  rw [Adjunction.homEquiv_unit, Functor.map_comp, Adjunction.right_triangle_components_assoc]

/-- `ℓ_*` sends the identity class of `X` to the class of the looping map `ℓ` itself. -/
theorem loopingMap_id (X : PointedTopCat.{u}) :
    loopingMap X X (𝟙 _) =
      (Quotient.functor homotopic).map (suspensionLoopAdjunction.counit.app X) :=
  Category.comp_id _

/-- Based homotopy is a congruence on `T` (used to read equalities in `hT`). -/
instance congruence_homotopic : Congruence homotopic.{u} :=
  have pt_eq {X Y : PointedTopCat.{u}} (f : X ⟶ Y) : f.right.hom X.pt = Y.pt :=
    ConcreteCategory.congr_hom (Under.w f) PUnit.unit
  { equivalence := ⟨fun f ↦ ContinuousMap.HomotopicWith.refl _ (Set.mapsTo_singleton.mpr
        (pt_eq f)), fun h ↦ ContinuousMap.HomotopicWith.symm h,
      fun h h' ↦ ContinuousMap.HomotopicWith.trans h h'⟩
    comp_left := fun f _ _ ⟨F⟩ ↦ ⟨⟨F.toHomotopy.compContinuousMap f.right.hom,
      fun t _ hx ↦ by
        rw [Set.mem_singleton_iff.mp hx]
        exact (F.prop t) (pt_eq f)⟩⟩
    comp_right := fun g ⟨F⟩ ↦ ⟨⟨(ContinuousMap.Homotopy.refl g.right.hom).comp F.toHomotopy,
      fun t _ hx ↦ by
        rw [Set.mem_singleton_iff.mp hx]
        exact (congrArg g.right.hom ((F.prop t) rfl)).trans (pt_eq g)⟩⟩ }

/-- Based homotopies of maps `ΣA → B` are based homotopies of their adjoints `A → ΩB`. -/
theorem homotopic_homEquiv_iff {A B : PointedTopCat.{u}} (a b : suspension.obj A ⟶ B) :
    homotopic (suspensionLoopAdjunction.homEquiv _ _ a) (suspensionLoopAdjunction.homEquiv _ _ b)
      ↔ homotopic a b := by
  have hpt : ∀ x s, SuspensionCollapsed A.pt (x, s) →
      (Quot.mk _ (x, s) : (suspension.obj A).right) = (suspension.obj A).pt :=
    fun _ _ hc ↦ Quot.sound ⟨hc, .inl rfl⟩
  constructor
  · rintro ⟨K⟩
    have hK : ∀ t, K (t, A.pt) = Path.refl B.pt := fun t ↦ (K.prop t) rfl
    have hKc : Continuous fun p : I × A.right ↦ (show Path B.pt B.pt from K p) := K.continuous
    have hc : ∀ t (q : A.right × I), SuspensionCollapsed A.pt q →
        (show Path B.pt B.pt from K (t, q.1)) q.2 = B.pt := by
      rintro t ⟨x, s⟩ (rfl | rfl | rfl)
      exacts [by rw [hK]; rfl, Path.source _, Path.target _]
    let H : I × (suspension.obj A).right → B.right := fun p ↦
      Quot.lift (fun q : A.right × I ↦ (show Path B.pt B.pt from K (p.1, q.1)) q.2)
        (fun q q' hqq ↦ (hc _ q hqq.1).trans (hc _ q' hqq.2).symm) p.2
    have hH : Continuous H := isQuotientMap_quot_mk.continuous_lift_prod_right
      ((Path.continuous_uncurry_iff.mpr hKc).comp ((continuous_fst.prodMk
        (continuous_fst.comp continuous_snd)).prodMk (continuous_snd.comp continuous_snd)))
    refine ⟨⟨⟨⟨H, hH⟩, fun q ↦ ?_, fun q ↦ ?_⟩, fun t q hq ↦ ?_⟩⟩
    · induction q using Quot.ind with | mk q => ?_
      exact congrArg (fun γ : Path B.pt B.pt ↦ γ q.2) (K.apply_zero q.1)
    · induction q using Quot.ind with | mk q => ?_
      exact congrArg (fun γ : Path B.pt B.pt ↦ γ q.2) (K.apply_one q.1)
    · rw [Set.mem_singleton_iff.mp hq]
      exact hc t (A.pt, 0) (.inl rfl)
  · rintro ⟨F⟩
    have hF : ∀ t, F (t, (suspension.obj A).pt) = B.pt := fun t ↦ (F.prop t) rfl
    let G : I × A.right → Path B.pt B.pt := fun p ↦
      ⟨⟨fun s ↦ F (p.1, Quot.mk _ (p.2, s)), F.continuous.comp
          (continuous_const.prodMk
            (continuous_quot_mk.comp (continuous_const.prodMk continuous_id)))⟩,
        (congrArg (fun q ↦ F (p.1, q)) (hpt _ _ (.inr (.inl rfl)))).trans (hF _),
        (congrArg (fun q ↦ F (p.1, q)) (hpt _ _ (.inr (.inr rfl)))).trans (hF _)⟩
    have hG : Continuous G := Path.continuous_uncurry_iff.mp
      (F.continuous.comp ((continuous_fst.comp continuous_fst).prodMk
        (continuous_quot_mk.comp ((continuous_snd.comp continuous_fst).prodMk continuous_snd))))
    exact ⟨⟨⟨⟨G, hG⟩, fun x ↦ Path.ext (funext fun s ↦ F.apply_zero _),
        fun x ↦ Path.ext (funext fun s ↦ F.apply_one _)⟩,
      fun t x hx ↦ by
        rw [Set.mem_singleton_iff.mp hx]
        exact Path.ext (funext fun s ↦
          (congrArg (fun q ↦ F (t, q)) (hpt _ _ (.inl rfl))).trans (hF t))⟩⟩

/-- Characterisation: `ℓ_*[f] = [g]` in `[SΩX, Y]₀` iff the adjoint `ΩX → ΩY` of `g` is based
homotopic to `Ωf` (`ℓ_*` followed by `[SΩX, Y]₀ ≅ [ΩX, ΩY]₀` is `[f] ↦ [Ωf]`). -/
theorem loopingMap_eq_iff {X Y : PointedTopCat.{u}} (f : X ⟶ Y)
    (g : suspension.obj (loop.obj X) ⟶ Y) :
    loopingMap X Y ((Quotient.functor homotopic).map f) = (Quotient.functor homotopic).map g ↔
      homotopic (suspensionLoopAdjunction.homEquiv _ _ g) (loop.map f) := by
  rw [loopingMap, ← Functor.map_comp, Quotient.functor_map_eq_iff, ← homotopic_homEquiv_iff,
    suspensionLoopAdjunction_homEquiv_counit_comp]
  exact ⟨fun h ↦ (congruence_homotopic.equivalence).symm h,
    fun h ↦ (congruence_homotopic.equivalence).symm h⟩

/-- The reduced suspension of `S⁰` is homeomorphic to the circle `S¹`. -/
theorem nonempty_homeomorph_suspension_sphereZero_circle :
    Nonempty ((suspension.obj sphereZeroPt).right ≃ₜ Circle) := by
  have : Fact ((0 : ℝ) < 1) := ⟨one_pos⟩
  let g : Bool × I → AddCircle (1 : ℝ) := fun p ↦
    (((if p.1 then (1 : ℝ) else 0) * (p.2 : ℝ) : ℝ) : AddCircle (1 : ℝ))
  have hgc : Continuous g := (AddCircle.continuous_mk' 1).comp
    (((continuous_of_discreteTopology (f := fun b : Bool ↦ if b then (1 : ℝ) else 0)).comp
      continuous_fst).mul (continuous_subtype_val.comp continuous_snd))
  have hg0 : ∀ p : Bool × I, SuspensionCollapsed false p → g p = ((0 : ℝ) : AddCircle (1 : ℝ)) := by
    rintro ⟨b, t⟩ h
    obtain rfl | rfl | rfl : b = false ∨ t = 0 ∨ t = 1 := h
    · simp only [ite_mul, one_mul, zero_mul, Bool.false_eq_true, ↓reduceIte,
        QuotientAddGroup.mk_zero, g]
    · simp only [ite_mul, one_mul, zero_mul, Set.Icc.coe_zero, ite_self,
        QuotientAddGroup.mk_zero, g]
    · cases b <;> simp only [ite_mul, one_mul, zero_mul, Bool.false_eq_true, ↓reduceIte,
        Set.Icc.coe_one, QuotientAddGroup.mk_zero, QuotientAddGroup.eq_zero_iff,
        AddSubgroup.mem_zmultiples, g]
  let G : (suspension.obj sphereZeroPt).right → AddCircle (1 : ℝ) :=
    Quot.lift g fun p q h ↦ (hg0 p h.1).trans (hg0 q h.2).symm
  have hGc : Continuous G := continuous_quot_lift _ hgc
  have hI : ∀ t : I, t ≠ 1 → (t : ℝ) ∈ Set.Ico (0 : ℝ) (0 + 1) := fun t ht ↦
    ⟨t.2.1, by rw [zero_add]; exact lt_of_le_of_ne t.2.2 fun e ↦ ht (Subtype.ext e)⟩
  have hgood : ∀ p : Bool × I, ¬ SuspensionCollapsed false p →
      p.1 = true ∧ g p = ((p.2 : ℝ) : AddCircle (1 : ℝ)) ∧ (p.2 : ℝ) ∈ Set.Ico (0 : ℝ) (0 + 1) ∧
        p.2 ≠ 0 := by
    rintro ⟨b, t⟩ h
    simp only [SuspensionCollapsed, not_or] at h
    obtain ⟨hb, h0, h1⟩ := h
    obtain rfl : b = true := by simpa using hb
    exact ⟨rfl, by simp only [ite_mul, one_mul, zero_mul, ↓reduceIte, g], hI t h1, h0⟩
  have h0 : (0 : ℝ) ∈ Set.Ico (0 : ℝ) (0 + 1) := ⟨le_rfl, by norm_num⟩
  have hinj : Function.Injective G := by
    intro a b hab
    rcases Quot.exists_rep a with ⟨p, rfl⟩
    rcases Quot.exists_rep b with ⟨q, rfl⟩
    change g p = g q at hab
    by_cases hp : SuspensionCollapsed false p <;> by_cases hq : SuspensionCollapsed false q
    · exact Quot.sound ⟨hp, hq⟩
    · obtain ⟨-, hgq, hqI, hq0⟩ := hgood q hq
      rw [hg0 p hp, hgq] at hab
      exact absurd (Subtype.ext ((AddCircle.coe_eq_coe_iff_of_mem_Ico h0 hqI).1 hab).symm) hq0
    · obtain ⟨-, hgp, hpI, hp0⟩ := hgood p hp
      rw [hg0 q hq, hgp] at hab
      exact absurd (Subtype.ext ((AddCircle.coe_eq_coe_iff_of_mem_Ico hpI h0).1 hab)) hp0
    · obtain ⟨hp1, hgp, hpI, -⟩ := hgood p hp
      obtain ⟨hq1, hgq, hqI, -⟩ := hgood q hq
      rw [hgp, hgq] at hab
      rw [show p = q from Prod.ext (hp1.trans hq1.symm)
        (Subtype.ext ((AddCircle.coe_eq_coe_iff_of_mem_Ico hpI hqI).1 hab))]
  have hsurj : Function.Surjective G := by
    intro z
    obtain ⟨⟨x, hx0, hx1⟩, hx⟩ : ∃ x : Set.Ico (0 : ℝ) (0 + 1), ((x : ℝ) : AddCircle (1 : ℝ)) = z :=
      ⟨AddCircle.equivIco 1 0 z, AddCircle.coe_equivIco⟩
    refine ⟨Quot.mk _ (true, ⟨x, hx0, by linarith⟩), ?_⟩
    change g _ = z
    simpa [g] using hx
  have : CompactSpace (suspension.obj sphereZeroPt).right := Quot.compactSpace (X := Bool × I)
  exact ⟨(hGc.homeoOfEquivCompactToT2 (f := Equiv.ofBijective G ⟨hinj, hsurj⟩)).trans
    (AddCircle.homeomorphCircle one_ne_zero)⟩

end PointedTopCat.SuspensionSanity
