import Canon.RepresentationTheory.Smooth.LGroup.Length
import Mathlib.Topology.AlexandrovDiscrete

open CategoryTheory MeasureTheory Representation SmoothRep
open scoped NNReal

noncomputable section

namespace Representation.LengthSanity

/-- The modular character of a commutative locally compact group is trivial. -/
theorem modularCharacter_eq_one_of_comm {H : Type*} [Group H] [TopologicalSpace H]
    [IsTopologicalGroup H] [LocallyCompactSpace H] (hH : ∀ a b : H, a * b = b * a) (h : H) :
    Measure.modularCharacter h = 1 := by
  borelize H
  change Measure.modularCharacterFun h = 1
  rw [Measure.modularCharacterFun_eq_haarScalarFactor Measure.haar h]
  have e : Measure.map (· * h) (Measure.haar : Measure H) = Measure.map (h * ·) Measure.haar := by
    congr 1; funext x; exact hH x h
  simp only [e, map_mul_left_eq_self, Measure.haarScalarFactor_self]

/-- The tautological representation of the monoid `End(ℂ²)` on `ℂ²`. -/
def tautRep : Representation ℂ (Module.End ℂ (Fin 2 → ℂ)) (Fin 2 → ℂ) := MonoidHom.id _

/-- `ℂ²` is irreducible under all its endomorphisms: `v ≠ 0` is sent to any `w`. -/
instance isIrreducible_tautRep : tautRep.IsIrreducible where
  exists_pair_ne := ⟨⊥, ⊤, fun h => bot_ne_top (congrArg Subrepresentation.toSubmodule h)⟩
  eq_bot_or_eq_top W := by
    by_cases h : W.toSubmodule = ⊥
    · exact Or.inl (Subrepresentation.toSubmodule_injective h)
    · right
      obtain ⟨v, hv, hv0⟩ := (Submodule.ne_bot_iff _).1 h
      obtain ⟨i, hi⟩ := Function.ne_iff.1 hv0
      refine Subrepresentation.toSubmodule_injective (eq_top_iff.2 fun w _ => ?_)
      have key := W.apply_mem_toSubmodule
        ((LinearMap.toSpanSingleton ℂ _ w) ∘ₗ ((v i)⁻¹ • LinearMap.proj i)) hv
      have e : tautRep ((LinearMap.toSpanSingleton ℂ _ w) ∘ₗ ((v i)⁻¹ • LinearMap.proj i)) v =
          w := by
        show ((v i)⁻¹ * v i) • w = w
        rw [inv_mul_cancel₀ hi, one_smul]
      rwa [e] at key

/-- The trivial representation of the discrete group `ℤ` (written multiplicatively) on `ℂ`. -/
abbrev trivX : SmoothRep (Multiplicative ℤ) :=
  ⟨Rep.trivial ℂ (Multiplicative ℤ) ℂ, fun _ => ⟨⊤, isOpen_univ, fun _ _ => rfl⟩⟩

/-- The trivial representation of `ℤ` on the zero space. -/
abbrev zeroX : SmoothRep (Multiplicative ℤ) :=
  ⟨Rep.trivial ℂ (Multiplicative ℤ) PUnit.{1}, fun _ => ⟨⊤, isOpen_univ, fun _ _ => rfl⟩⟩

/-- The trivial representation of `ℤ` on `ℂ²`. -/
abbrev triv2X : SmoothRep (Multiplicative ℤ) :=
  ⟨Rep.trivial ℂ (Multiplicative ℤ) (Fin 2 → ℂ), fun _ => ⟨⊤, isOpen_univ, fun _ _ => rfl⟩⟩

/-- A one-dimensional representation is irreducible. -/
instance isIrreducible_trivX : trivX.obj.ρ.IsIrreducible where
  exists_pair_ne := ⟨⊥, ⊤, fun h => bot_ne_top (congrArg Subrepresentation.toSubmodule h)⟩
  eq_bot_or_eq_top W := by
    by_cases h : W.toSubmodule = ⊥
    · exact Or.inl (Subrepresentation.toSubmodule_injective h)
    · right
      obtain ⟨v, hv, hv0⟩ := (Submodule.ne_bot_iff _).1 h
      refine Subrepresentation.toSubmodule_injective (eq_top_iff.2 fun w _ => ?_)
      have key := W.toSubmodule.smul_mem ((w : ℂ) * (v : ℂ)⁻¹) hv
      have e : ((w : ℂ) * (v : ℂ)⁻¹) • v = w := by
        show (w : ℂ) * (v : ℂ)⁻¹ * (v : ℂ) = w
        exact inv_mul_cancel_right₀ hv0 _
      rwa [e] at key

/-- `trivX` as an object of `Irr ℤ`. -/
def trivIrr : Irr (Multiplicative ℤ) := ⟨trivX, isIrreducible_trivX⟩

/-- The class of the trivial representation in `Irr ℤ`. -/
def trivClass : IrrClasses (Multiplicative ℤ) :=
  Quotient.mk (isIsomorphicSetoid (Irr (Multiplicative ℤ))) trivIrr

/-- `π ≅ π/0` when `W₁ = 0` and `W₂ = π`. -/
def isoSubquotient {G : Type*} [Group G] [TopologicalSpace G] (X : SmoothRep G)
    (W₁ W₂ : Subrepresentation X.obj.ρ) (h₁ : W₁.toSubmodule = ⊥) (h₂ : W₂.toSubmodule = ⊤) :
    X ≅ X.subquotient W₁ W₂ :=
  ObjectProperty.isoMk _ (Rep.mkIso (Representation.Equiv.mk (ρ := X.obj.ρ)
    (σ := (X.subquotient W₁ W₂).obj.ρ)
    ((LinearEquiv.ofTop _ h₂).symm ≪≫ₗ (Submodule.quotEquivOfEqBot
      (W₁.toSubmodule.comap W₂.toSubmodule.subtype)
      (by rw [h₁, Submodule.comap_bot, Submodule.ker_subtype])).symm)
    fun _ => LinearMap.ext fun _ => rfl))

/-- The scalar representation `z ↦ z·` of `ℂˣ` on `ℂ`. -/
def scalarRep : Representation ℂ ℂˣ ℂ where
  toFun g := (g : ℂ) • LinearMap.id
  map_one' := by ext; simp
  map_mul' a b := by ext; simp [mul_comm]

/-- `l = 1` for the irreducible 2-dimensional tautological representation (not `dim = 2`). -/
theorem length_tautRep : tautRep.length = 1 := by
  have := (irreducible_iff_isSimpleModule_asModule tautRep).1 isIrreducible_tautRep
  exact Module.length_eq_one _ _

/-- `l(ℂ) = 1` for the trivial character. -/
theorem length_trivX : trivX.obj.ρ.length = 1 := by
  have := (irreducible_iff_isSimpleModule_asModule trivX.obj.ρ).1 isIrreducible_trivX
  exact Module.length_eq_one _ _

/-- `l(0) = 0`. -/
theorem length_zeroX : zeroX.obj.ρ.length = 0 := by
  have : Subsingleton zeroX.obj.ρ.asModule := inferInstanceAs (Subsingleton PUnit)
  exact Module.length_eq_zero

/-- Agreement with Mathlib: for a trivial action, `l(π) = Module.length ℂ V` (the dimension). -/
theorem length_trivial (G V : Type*) [Monoid G] [AddCommGroup V] [Module ℂ V] :
    (Representation.trivial ℂ G V).length = Module.length ℂ V := by
  rw [Representation.length, Module.length, Module.length, WithBot.unbot_inj]
  exact Order.krullDim_eq_of_orderIso
    ((Subrepresentation.subrepresentationSubmoduleOrderIso
      (ρ := Representation.trivial ℂ G V)).symm.trans
      ({ toFun := Subrepresentation.toSubmodule
         invFun := fun W => ⟨W, fun _ _ hv => hv⟩
         left_inv := fun _ => rfl
         right_inv := fun _ => rfl
         map_rel_iff' := Iff.rfl } :
        Subrepresentation (Representation.trivial ℂ G V) ≃o Submodule ℂ V))

/-- `l(ℂ²) = 2` for the trivial action. -/
theorem length_triv2X : triv2X.obj.ρ.length = 2 := by
  refine (length_trivial (Multiplicative ℤ) (Fin 2 → ℂ)).trans ?_
  rw [Module.length_eq_finrank, Module.finrank_fin_fun]
  rfl

/-- `W/W = 0`. -/
theorem subsingleton_subquotient_self {G : Type*} [Group G] [TopologicalSpace G]
    (X : SmoothRep G) (W : Subrepresentation X.obj.ρ) :
    Subsingleton (X.subquotient W W).obj.V := by
  show Subsingleton (W.toSubmodule ⧸ W.toSubmodule.comap W.toSubmodule.subtype)
  refine ⟨fun a b => ?_⟩
  obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ a
  obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ b
  exact (Submodule.Quotient.eq _).2 (x - y).2

/-- `π/0 ≠ 0` for `π = ℂ`: the subquotient `⊤/⊥` is not the zero space. -/
theorem nontrivial_subquotient_bot_top : Nontrivial (trivX.subquotient ⊥ ⊤).obj.V := by
  refine ⟨Submodule.Quotient.mk
    (⟨(1 : ℂ), Submodule.mem_top⟩ : (⊤ : Subrepresentation trivX.obj.ρ).toSubmodule), 0,
    fun h => ?_⟩
  have h' := Submodule.mem_comap.1 ((Submodule.Quotient.mk_eq_zero _).1 h)
  exact one_ne_zero (α := ℂ) ((Submodule.mem_bot ℂ).1 h')

/-- Agreement: the subquotient object is `Rep.of` the quotient representation `W₂/(W₁ ∩ W₂)`. -/
theorem subquotient_obj {G : Type*} [Group G] [TopologicalSpace G] (X : SmoothRep G)
    (W₁ W₂ : Subrepresentation X.obj.ρ) :
    (X.subquotient W₁ W₂).obj = Rep.of (W₂.toRepresentation.quotient
      (W₁.toSubmodule.comap W₂.toSubmodule.subtype)
      fun g x hx => W₁.apply_mem_toSubmodule (v := (x : X.obj.V)) g hx) :=
  rfl

/-- A factor `W₂/W₁` with `W₁ ⋖ W₂` (a step of a Jordan–Hölder series) is irreducible. -/
theorem isIrreducible_subquotient_of_covBy {G : Type*} [Group G] [TopologicalSpace G]
    (X : SmoothRep G) {W₁ W₂ : Subrepresentation X.obj.ρ} (h : W₁ ⋖ W₂) :
    (X.subquotient W₁ W₂).obj.ρ.IsIrreducible := by
  set Q := W₁.toSubmodule.comap W₂.toSubmodule.subtype
  change IsSimpleOrder (Subrepresentation (X.subquotient W₁ W₂).obj.ρ)
  have hmk : ∀ w : W₂.toSubmodule, ((Submodule.Quotient.mk w : W₂.toSubmodule ⧸ Q) :
      (X.subquotient W₁ W₂).obj.V) = 0 ↔ (w : X.obj.V) ∈ W₁.toSubmodule := fun w =>
    (Submodule.Quotient.mk_eq_zero _).trans Submodule.mem_comap
  refine { exists_pair_ne := ?_, eq_bot_or_eq_top := fun U => ?_ }
  · obtain ⟨x, hx₂, hx₁⟩ := SetLike.exists_of_lt h.lt
    refine ⟨⊥, ⊤, fun e => hx₁ ((hmk ⟨x, hx₂⟩).1 ?_)⟩
    have hx : (Submodule.Quotient.mk (p := Q) ⟨x, hx₂⟩ : (X.subquotient W₁ W₂).obj.V) ∈
        (⊤ : Subrepresentation (X.subquotient W₁ W₂).obj.ρ).toSubmodule :=
      Submodule.mem_top (R := ℂ) (M := (X.subquotient W₁ W₂).obj.V)
    rw [← e] at hx
    exact hx
  let P : Subrepresentation X.obj.ρ :=
    { toSubmodule := (U.toSubmodule.comap (Q.mkQ : W₂.toSubmodule →ₗ[ℂ] _)).map
        W₂.toSubmodule.subtype
      apply_mem_toSubmodule := by
        rintro g _ ⟨w, hw, rfl⟩
        exact ⟨W₂.toRepresentation g w, U.apply_mem_toSubmodule g hw, rfl⟩ }
  have h₁ : W₁ ≤ P := fun x hx =>
    ⟨⟨x, h.le hx⟩, by
      change (Submodule.Quotient.mk _ : W₂.toSubmodule ⧸ Q) ∈ U.toSubmodule
      rw [(hmk ⟨x, h.le hx⟩).2 hx]
      exact zero_mem _, rfl⟩
  have h₂ : P ≤ W₂ := by
    rintro _ ⟨w, -, rfl⟩
    exact w.2
  rcases h.eq_or_eq h₁ h₂ with hP | hP
  · left
    refine Subrepresentation.toSubmodule_injective (eq_bot_iff.2 fun u hu => ?_)
    obtain ⟨w, rfl⟩ := Submodule.mkQ_surjective Q u
    have : (w : X.obj.V) ∈ P.toSubmodule := ⟨w, hu, rfl⟩
    rw [hP] at this
    exact (Submodule.mem_bot ℂ).2 ((hmk w).2 this)
  · right
    refine Subrepresentation.toSubmodule_injective (eq_top_iff.2 fun u _ => ?_)
    obtain ⟨w, rfl⟩ := Submodule.mkQ_surjective Q u
    have : (w : X.obj.V) ∈ P.toSubmodule := by rw [hP]; exact w.2
    obtain ⟨w', hw', e⟩ := this
    rw [← Subtype.ext e]
    exact hw'

/-- `JH(ℂ) ∋ [ℂ]`: an irreducible representation is its own constituent. -/
theorem trivClass_mem_jordanHolderSet : trivClass ∈ trivX.jordanHolderSet :=
  ⟨trivIrr, rfl, ⊥, ⊤, bot_le, ⟨isoSubquotient trivX ⊥ ⊤ rfl rfl⟩⟩

/-- `JH(0) = ∅`. -/
theorem jordanHolderSet_zeroX : zeroX.jordanHolderSet = ∅ := by
  refine Set.eq_empty_of_forall_notMem fun ω ⟨Y, _, W₁, W₂, _, ⟨e⟩⟩ => ?_
  have hsub : Subsingleton (zeroX.subquotient W₁ W₂).obj.V := by
    show Subsingleton (W₂.toSubmodule ⧸ W₁.toSubmodule.comap W₂.toSubmodule.subtype)
    refine ⟨fun a b => ?_⟩
    obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ a
    obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ b
    rw [show x = y from Subtype.ext (Subsingleton.elim (α := PUnit) _ _)]
  have : Subsingleton Y.obj.obj.V := @Equiv.subsingleton _ _
    (Representation.equivOfIso ((ObjectProperty.ι _).mapIso e)).toLinearEquiv.toEquiv hsub
  have := Y.property
  exact (bot_ne_top : (⊥ : Subrepresentation Y.obj.obj.ρ) ≠ ⊤) (Subrepresentation.ext
    (eq_top_iff.2 fun v _ => by rw [Subsingleton.elim v 0]; exact zero_mem _))

/-- `JH⁰(ℂ) = {[ℂ]}`: the one factor `⊤/⊥` of the trivial character is counted once (the factors
`s(i)/s(i+1) = 0` would give `0`). -/
theorem jordanHolderMultiset_trivX :
    trivX.jordanHolderMultiset (by rw [length_trivX]; exact ENat.one_ne_top) = {trivClass} := by
  have hfin : IsFiniteLength (MonoidAlgebra ℂ (Multiplicative ℤ)) trivX.obj.ρ.asModule :=
    Module.length_ne_top_iff.1
      (show trivX.obj.ρ.length ≠ ⊤ by rw [length_trivX]; exact ENat.one_ne_top)
  simp only [SmoothRep.jordanHolderMultiset, dif_pos hfin]
  set s := (isFiniteLength_iff_exists_compositionSeries.1 hfin).choose with hs
  obtain ⟨hhead, hlast⟩ : s.head = ⊥ ∧ s.last = ⊤ :=
    (isFiniteLength_iff_exists_compositionSeries.1 hfin).choose_spec
  have hlen : s.length = 1 := by
    have h1 : (s.length : ℕ∞) = 1 :=
      (Module.length_compositionSeries s hhead hlast).trans length_trivX
    exact_mod_cast h1
  have hbot : Subrepresentation.ofSubmodule' s.head = ⊥ := by
    rw [hhead]
    exact (Subrepresentation.subrepresentationSubmoduleOrderIso (ρ := trivX.obj.ρ)).symm.map_bot
  have htop : Subrepresentation.ofSubmodule' s.last = ⊤ := by
    rw [hlast]
    exact (Subrepresentation.subrepresentationSubmoduleOrderIso (ρ := trivX.obj.ρ)).symm.map_top
  have hfac : ∀ i : Fin s.length, Subrepresentation.ofSubmodule' (s.toFun i.castSucc) = ⊥ ∧
      Subrepresentation.ofSubmodule' (s.toFun i.succ) = ⊤ := by
    intro i
    have hi : i.val = 0 := by have := i.isLt; omega
    have h0 : i.castSucc = 0 := Fin.ext hi
    have h1 : i.succ = Fin.last _ := Fin.ext (by simp [hi, hlen])
    rw [h0, h1]
    exact ⟨hbot, htop⟩
  refine Eq.trans (congrArg (⇑Finsupp.toMultiset) ?_)
    ((Finsupp.toMultiset_single trivClass 1).trans (one_nsmul _))
  ext ω
  simp only [Finsupp.ofSupportFinite_coe]
  by_cases hω : trivClass = ω
  · subst hω
    refine Eq.trans ?_ Finsupp.single_eq_same.symm
    rw [Nat.card_congr (Equiv.subtypeUnivEquiv fun i => ?_), Nat.card_eq_fintype_card,
      Fintype.card_fin, hlen]
    rw [(hfac i).1, (hfac i).2]
    exact ⟨trivIrr, rfl, ⟨isoSubquotient trivX ⊥ ⊤ rfl rfl⟩⟩
  · refine Eq.trans ?_ (Finsupp.single_eq_of_ne' hω).symm
    rw [Nat.card_eq_zero]
    refine Or.inl ⟨fun ⟨i, Y, hY, ⟨e⟩⟩ => hω ?_⟩
    rw [(hfac i).1, (hfac i).2] at e
    rw [← hY]
    exact (Quotient.sound (s := isIsomorphicSetoid _)
      ⟨ObjectProperty.isoMk _ (e ≪≫ (isoSubquotient trivX ⊥ ⊤ rfl rfl).symm)⟩).symm

/-- Agreement with Mathlib: `JH⁰(ℂ)` is `Finsupp.toMultiset` of the multiplicity `[ℂ] ↦ 1`. -/
theorem jordanHolderMultiset_trivX_eq_toMultiset :
    trivX.jordanHolderMultiset (by rw [length_trivX]; exact ENat.one_ne_top) =
      Finsupp.toMultiset (Finsupp.single trivClass 1) := by
  rw [jordanHolderMultiset_trivX, Finsupp.toMultiset_single, one_nsmul]

/-- `JH⁰(0) = 0`: the zero representation has no irreducible factor. -/
theorem jordanHolderMultiset_zeroX (h : zeroX.obj.ρ.length ≠ ⊤) :
    zeroX.jordanHolderMultiset h = 0 := by
  have hsub : ∀ W₁ W₂ : Subrepresentation zeroX.obj.ρ,
      Subsingleton (zeroX.subquotient W₁ W₂).obj.V := fun W₁ W₂ => by
    show Subsingleton (W₂.toSubmodule ⧸ W₁.toSubmodule.comap W₂.toSubmodule.subtype)
    refine ⟨fun a b => ?_⟩
    obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ a
    obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ b
    rw [show x = y from Subtype.ext (Subsingleton.elim (α := PUnit) _ _)]
  unfold SmoothRep.jordanHolderMultiset
  split_ifs with hfin
  · convert map_zero (Finsupp.toMultiset (α := IrrClasses (Multiplicative ℤ))) using 2
    ext ω
    simp only [Finsupp.ofSupportFinite_coe, Finsupp.coe_zero, Pi.zero_apply]
    rw [Nat.card_eq_zero]
    refine Or.inl ⟨fun ⟨_, Y, _, ⟨e⟩⟩ => ?_⟩
    have : Subsingleton Y.obj.obj.V := @Equiv.subsingleton _ _
      (Representation.equivOfIso ((ObjectProperty.ι _).mapIso e)).toLinearEquiv.toEquiv
      (hsub _ _)
    have := Y.property
    exact (bot_ne_top : (⊥ : Subrepresentation Y.obj.obj.ρ) ≠ ⊤) (Subrepresentation.ext
      (eq_top_iff.2 fun v _ => by rw [Subsingleton.elim v 0]; exact zero_mem _))
  · rfl

/-- `card JH⁰(π) = l(π)`: each factor of the Jordan–Hölder series is irreducible and is counted
once, under its class (false for a count of each class once, which gives `card JH(π)`). -/
theorem card_jordanHolderMultiset {G : Type*} [Group G] [TopologicalSpace G] (X : SmoothRep G)
    (h : X.obj.ρ.length ≠ ⊤) :
    ((X.jordanHolderMultiset h).card : ℕ∞) = X.obj.ρ.length := by
  classical
  have hfin : IsFiniteLength (MonoidAlgebra ℂ G) X.obj.ρ.asModule := Module.length_ne_top_iff.1 h
  simp only [SmoothRep.jordanHolderMultiset, dif_pos hfin]
  set s := (isFiniteLength_iff_exists_compositionSeries.1 hfin).choose
  obtain ⟨hhead, hlast⟩ : s.head = ⊥ ∧ s.last = ⊤ :=
    (isFiniteLength_iff_exists_compositionSeries.1 hfin).choose_spec
  let F : Fin s.length → SmoothRep G := fun i => X.subquotient
    (.ofSubmodule' (s i.castSucc)) (.ofSubmodule' (s i.succ))
  have hirr : ∀ i, (F i).obj.ρ.IsIrreducible := fun i =>
    isIrreducible_subquotient_of_covBy X
      ((apply_covBy_apply_iff
        (Subrepresentation.subrepresentationSubmoduleOrderIso (ρ := X.obj.ρ)).symm).2 (s.step i))
  let c : Fin s.length → IrrClasses G := fun i =>
    Quotient.mk (isIsomorphicSetoid (Irr G)) ⟨F i, hirr i⟩
  have key : ∀ i ω, (∃ Y : Irr G, Quotient.mk (isIsomorphicSetoid (Irr G)) Y = ω ∧
      Nonempty (Y.obj ≅ F i)) ↔ ω = c i := by
    refine fun i ω => ⟨fun ⟨Y, hY, ⟨e⟩⟩ => hY ▸ Quotient.sound ⟨ObjectProperty.isoMk _ e⟩,
      fun hω => ⟨⟨F i, hirr i⟩, hω.symm, ⟨Iso.refl _⟩⟩⟩
  refine Eq.trans ?_ (Module.length_compositionSeries s hhead hlast)
  refine congrArg Nat.cast ?_
  refine (congrArg Multiset.card (?_ : _ = Multiset.map c Finset.univ.val)).trans
    (by rw [Multiset.card_map, Finset.card_val, Finset.card_univ, Fintype.card_fin])
  ext ω
  rw [Finsupp.count_toMultiset, Multiset.count_map, Finsupp.ofSupportFinite_coe,
    Nat.card_eq_fintype_card, Fintype.card_subtype, ← Finset.filter_val, Finset.card_val]
  exact congrArg Finset.card (Finset.filter_congr fun i _ => key i ω)

/-- A member of `JH⁰(π)` is the class of a factor `W₂/W₁` with `W₁ ⋖ W₂`. -/
theorem exists_covBy_of_mem_jordanHolderMultiset {G : Type*} [Group G] [TopologicalSpace G]
    (X : SmoothRep G) (h : X.obj.ρ.length ≠ ⊤) {ω : IrrClasses G}
    (hω : ω ∈ X.jordanHolderMultiset h) :
    ∃ W₁ W₂ : Subrepresentation X.obj.ρ, W₁ ⋖ W₂ ∧ ∃ Y : Irr G,
      Quotient.mk (isIsomorphicSetoid (Irr G)) Y = ω ∧ Nonempty (Y.obj ≅ X.subquotient W₁ W₂) := by
  have hfin : IsFiniteLength (MonoidAlgebra ℂ G) X.obj.ρ.asModule := Module.length_ne_top_iff.1 h
  simp only [SmoothRep.jordanHolderMultiset, dif_pos hfin] at hω
  rw [Finsupp.mem_toMultiset, Finsupp.mem_support_iff, Finsupp.ofSupportFinite_coe] at hω
  obtain ⟨⟨i, hi⟩⟩ := (Nat.card_ne_zero.1 hω).1
  exact ⟨_, _, (apply_covBy_apply_iff
    (Subrepresentation.subrepresentationSubmoduleOrderIso (ρ := X.obj.ρ)).symm).2
      ((isFiniteLength_iff_exists_compositionSeries.1 hfin).choose.step i), hi⟩

/-- The Jordan–Hölder multiset of `triv2X` consists of the trivial class with multiplicity
`2`. -/
theorem jordanHolderMultiset_triv2X :
    triv2X.jordanHolderMultiset (by rw [length_triv2X]; exact ENat.ofNat_ne_top 2) =
      2 • {trivClass} := by
  rw [Multiset.nsmul_singleton, Multiset.eq_replicate]
  refine ⟨?_, fun ω hω => ?_⟩
  · have := card_jordanHolderMultiset triv2X (by rw [length_triv2X]; exact ENat.ofNat_ne_top 2)
    exact_mod_cast this.trans length_triv2X
  obtain ⟨W₁, W₂, hW, Y, rfl, ⟨e⟩⟩ := exists_covBy_of_mem_jordanHolderMultiset _ _ hω
  set Z := triv2X.subquotient W₁ W₂
  have hirr : Z.obj.ρ.IsIrreducible := isIrreducible_subquotient_of_covBy triv2X hW
  have htriv : ∀ g (v : Z.obj.V), Z.obj.ρ g v = v := fun g v => by
    obtain ⟨w, rfl⟩ := Submodule.mkQ_surjective _ v
    rfl
  let o : Subrepresentation Z.obj.ρ ≃o Submodule ℂ Z.obj.V :=
    { toFun := Subrepresentation.toSubmodule
      invFun := fun W => ⟨W, fun g v hv => by rw [htriv]; exact hv⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_rel_iff' := Iff.rfl }
  have : IsSimpleModule ℂ Z.obj.V := (isSimpleModule_iff _ _).2 o.symm.isSimpleOrder
  have : Nontrivial Z.obj.V := IsSimpleModule.nontrivial ℂ _
  obtain ⟨v, hv⟩ := exists_ne (0 : Z.obj.V)
  let f : ℂ ≃ₗ[ℂ] Z.obj.V := (LinearEquiv.toSpanNonzeroSingleton ℂ _ v hv).trans
    (LinearEquiv.ofTop _ (IsSimpleModule.span_singleton_eq_top ℂ hv))
  refine (Quotient.sound (s := isIsomorphicSetoid _) ⟨ObjectProperty.isoMk _ (e ≪≫ ?_)⟩)
  exact (ObjectProperty.isoMk _ (Rep.mkIso (Representation.Equiv.mk (ρ := trivX.obj.ρ)
    (σ := Z.obj.ρ) f fun g => LinearMap.ext fun x => (htriv g (f x)).symm))).symm

/-- Multiplication is a non-degenerate `χ⁻¹`-pairing of `z ↦ z·` and the trivial representation,
`χ = id`: `z⁻¹ · (z e₁) e₂ = e₁ e₂`. -/
theorem mul_mem_pairings_inv :
    LinearMap.mul ℂ ℂ ∈ pairings (MonoidHom.id ℂˣ)⁻¹ scalarRep (trivial ℂ ℂˣ ℂ) ∧
      (LinearMap.mul ℂ ℂ).SeparatingLeft ∧ (LinearMap.mul ℂ ℂ).SeparatingRight := by
  refine ⟨fun g e₁ e₂ => ?_, fun x hx => by simpa using hx 1, fun y hy => by simpa using hy 1⟩
  show ((g⁻¹ : ℂˣ) : ℂ) * ((g : ℂ) * e₁ * e₂) = e₁ * e₂
  rw [← mul_assoc, ← mul_assoc, Units.inv_mul, one_mul]

/-- Multiplication is not an `id`-pairing of `z ↦ z·` and the trivial representation. -/
theorem mul_not_mem_pairings_id :
    LinearMap.mul ℂ ℂ ∉ pairings (MonoidHom.id ℂˣ) scalarRep (trivial ℂ ℂˣ ℂ) := fun h => by
  have := h (Units.mk0 2 two_ne_zero) 1 1
  change (2 : ℂ) * (2 * 1 * 1) = 1 * 1 at this
  norm_num at this

/-- `B ∈ Bil(π₁, π₂)` iff `B(π₁(g)e₁, π₂(g)e₂) = mod_G(g) B(e₁, e₂)`, `mod_G = Δ_G⁻¹` Mathlib's
modular character. -/
theorem mem_bil_iff {G V₁ V₂ : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [AddCommMonoid V₁] [Module ℂ V₁] [AddCommMonoid V₂] [Module ℂ V₂]
    (ρ₁ : Representation ℂ G V₁) (ρ₂ : Representation ℂ G V₂) (B : V₁ →ₗ[ℂ] V₂ →ₗ[ℂ] ℂ) :
    B ∈ bil ρ₁ ρ₂ ↔ ∀ g e₁ e₂,
      B (ρ₁ g e₁) (ρ₂ g e₂) = ((Measure.modularCharacter g : ℝ) : ℂ) * B e₁ e₂ :=
  ⟨fun hB g e₁ e₂ => (Units.inv_mul_eq_iff_eq_mul _).1 (hB g e₁ e₂),
    fun hB g e₁ e₂ => (Units.inv_mul_eq_iff_eq_mul _).2 (hB g e₁ e₂)⟩

/-- On the (unimodular) discrete group `ℤ`, multiplication lies in `Bil(1, 1)`. -/
theorem mul_mem_bil_trivial :
    LinearMap.mul ℂ ℂ ∈ bil (trivial ℂ (Multiplicative ℤ) ℂ) (trivial ℂ (Multiplicative ℤ) ℂ) := by
  rw [mem_bil_iff]
  intro g e₁ e₂
  rw [modularCharacter_eq_one_of_comm mul_comm g]
  simp

end Representation.LengthSanity

