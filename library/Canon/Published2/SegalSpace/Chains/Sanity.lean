import Canon.HigherCat.SegalSpace.Sanity
import Canon.Lemmas.Links2.SegalSpace.ChainRecursion
import Canon.Published2.SegalSpace.Chains

/-!
# Tests for chains of arrows

* `isIso_segalMap_zero`, `exists_iso_hoPullback`: a chain of one arrow is an arrow, and a chain of
  `m + 2` arrows is a chain of `m + 1` arrows with one more arrow.
* `exists_iso_recursive`: the spaces of chains agree with those defined by recursion.
* `isSegalSpace_iff_segalMap`, `exists_not_isWeakEquivalence_segalMap`: a simplicial space with Kan
  levels is a Segal space exactly when all its Segal maps are weak equivalences, and not all are.
* `exists_mem_strictChains_iff`, `isWeakEquivalence_strict`: the chains whose paths are constant
  form the fibre product of the source. When the source map `X₁ ⟶ X₀` is a fibration it is included
  by a weak equivalence.
-/

namespace Published2.ChainSpaceSanity

universe u

open CategoryTheory Simplicial Opposite HigherCat MonoidalCategory CartesianMonoidalCategory

variable (X : SimplicialObject SSet.{u}) (m : ℕ)

/-- The Segal map of an arrow is the chain of this one arrow. -/
theorem segalMap_zero_last : segalMap X 0 ≫ chainSpace.last X 0 = 𝟙 (X _⦋1⦌) :=
  Published2.segalMap_zero_last X

/-- A chain of one arrow is an arrow. -/
theorem isIso_segalMap_zero : IsIso (segalMap X 0) :=
  Published2.isIso_segalMap_zero X

/-- A chain of `m + 2` arrows is a chain of `m + 1` arrows, one more arrow, and a path from the
target of the chain to the source of the arrow. -/
theorem exists_iso_hoPullback :
    ∃ e : chainSpace X (m + 1) ≅ hoPullback (chainSpace.target X m) (X.δ 1),
      e.hom ≫ hoPullback.fst _ _ = chainSpace.init X m ∧
        e.hom ≫ hoPullback.snd _ _ = chainSpace.last X (m + 1) := by
  have := chainSpace.isIso_toHoPullback X m
  exact ⟨asIso (chainSpace.toHoPullback X m), chainSpace.toHoPullback_fst X m,
    chainSpace.toHoPullback_snd X m⟩

variable {X m} in
/-- Adding one arrow to the chains of a space `P` that is isomorphic to the space of chains. -/
theorem exists_iso_succ {P : SSet.{u}} {t : P ⟶ X _⦋0⦌} {s : X _⦋m + 1⦌ ⟶ P}
    (e : P ≅ chainSpace X m) (he : e.hom ≫ chainSpace.target X m = t)
    (he' : s ≫ e.hom = segalMap X m) {d₁ d₀ : X _⦋1⦌ ⟶ X _⦋0⦌} (h₁ : d₁ = X.δ 1) (h₀ : d₀ = X.δ 0)
    (w : (X.map (SimplexCategory.subinterval (n := m + 1 + 1) 0 (m + 1) (by omega)).op ≫ s) ≫ t =
      X.map (SimplexCategory.subinterval (n := m + 1 + 1) (m + 1) 1 le_rfl).op ≫ d₁) :
    ∃ e' : hoPullback t d₁ ≅ chainSpace X (m + 1),
      e'.hom ≫ chainSpace.target X (m + 1) = hoPullback.snd t d₁ ≫ d₀ ∧
        hoPullback.lift w ≫ e'.hom = segalMap X (m + 1) :=
  chainSpace.exists_iso_succ e he he' h₁ h₀ w

/-- The space of chains and the Segal map agree with those defined by recursion, which add one
arrow at a time. -/
theorem exists_iso_recursive :
    ∃ e : (HigherCat.chainSpace X m).1 ≅ chainSpace X m,
      e.hom ≫ chainSpace.target X m = (HigherCat.chainSpace X m).2 ∧
        (HigherCat.segalMap X m).1 ≫ e.hom = segalMap X m := by
  have h₁ : X.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op = X.δ 1 := by
    rw [SimplicialObject.δ]
    congr 2
    ext i; fin_cases i; rfl
  have h₀ : X.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op = X.δ 0 := by
    rw [SimplicialObject.δ]
    congr 2
    ext i; fin_cases i; rfl
  induction m with
  | zero =>
    refine ⟨@asIso _ _ _ _ (segalMap X 0) (isIso_segalMap_zero X), ?_, Category.id_comp _⟩
    exact (congrArg (· ≫ X.δ 0) (segalMap_zero_last X)).trans
      ((Category.id_comp _).trans h₀.symm)
  | succ m ih =>
    obtain ⟨e, he, he'⟩ := ih
    exact exists_iso_succ e he he' h₁ h₀ (by
      rw [Category.assoc, (HigherCat.segalMap X m).2]
      exact map_subinterval_comp_map_const X (m + 1) 1)

/-- A simplicial space whose levels are Kan complexes is a Segal space exactly when all its Segal
maps are weak equivalences. -/
theorem isSegalSpace_iff_segalMap (hX : ∀ n : ℕ, SSet.KanComplex (X _⦋n⦌)) :
    IsSegalSpace X ↔ ∀ m : ℕ, IsWeakEquivalence (segalMap X m) := by
  rw [isSegalSpace_iff_forall_isWeakEquivalence_segalMap X hX]
  refine forall_congr' fun m ↦ ?_
  obtain ⟨e, -, he⟩ := exists_iso_recursive X m
  rw [← he]
  exact ⟨fun h ↦ h.comp (isWeakEquivalence_of_isIso _), fun h ↦
    IsWeakEquivalence.of_comp_right (isWeakEquivalence_of_isIso e.hom) h⟩

/-- Two composable arrows without a composite: the Segal maps of the inner horn of the triangle,
with discrete levels, are not all weak equivalences. -/
theorem exists_not_isWeakEquivalence_segalMap : ∃ m : ℕ, ¬ IsWeakEquivalence
    (segalMap ((Λ[2, 1] : SSet.{u}) ⋙ SimplicialObject.const (Type u)) m) := by
  by_contra! h
  exact not_isSegalSpace_horn_comp_discrete.{u}
    ((isSegalSpace_iff_segalMap _ fun _ ↦ discrete_kanComplex _).2 h)

/-! ### The fibre product -/

/-- The chains whose paths are constant. -/
noncomputable def strictChains : (chainSpace X m).Subcomplex where
  obj n := {c | ∀ i : Fin m, ArrowChain.path c i =
    (X.δ 0 ≫ pathSpace.const _).app n (ArrowChain.arrow c i.castSucc)}
  map f _ hc i := (congrArg _ (hc i)).trans (NatTrans.naturality_apply _ f _).symm

/-- Arrows are those of a chain with constant paths exactly when each starts where the one before it
ends. -/
theorem exists_mem_strictChains_iff (n : SimplexCategoryᵒᵖ) (a : Fin (m + 1) → (X _⦋1⦌).obj n) :
    (∃ c ∈ (strictChains X m).obj n, ArrowChain.arrow c = a) ↔
      ∀ i : Fin m, (X.δ 0).app n (a i.castSucc) = (X.δ 1).app n (a i.succ) := by
  have ev : ∀ (k : Fin 2) (e : (X _⦋1⦌).obj n), (pathSpace.ev _ k).app n
      ((X.δ 0 ≫ pathSpace.const _).app n e) = (X.δ 0).app n e := fun k e ↦ by
    rw [← NatTrans.comp_app_apply, Category.assoc, pathSpace.const_ev, Category.comp_id]
  constructor
  · rintro ⟨c, hc, rfl⟩ i
    have h := ArrowChain.path_end c i
    rw [hc i, ev] at h
    exact h
  · intro h
    exact ⟨⟨a, fun i ↦ (X.δ 0 ≫ pathSpace.const _).app n (a i.castSucc), fun i ↦ ev 0 _,
      fun i ↦ (ev 1 _).trans (h i)⟩, fun i ↦ rfl, rfl⟩

/-- A chain of `m + 2` arrows with constant paths is such a chain of `m + 1` arrows with an arrow
that starts where the chain ends. -/
theorem exists_isPullback_strictChains :
    ∃ q : (strictChains X (m + 1) : SSet.{u}) ⟶ (strictChains X m : SSet.{u}),
      q ≫ (strictChains X m).ι = (strictChains X (m + 1)).ι ≫ chainSpace.init X m ∧
        IsPullback ((strictChains X (m + 1)).ι ≫ chainSpace.last X (m + 1)) q (X.δ 1)
          ((strictChains X m).ι ≫ chainSpace.target X m) := by
  have hr : SSet.Subcomplex.range ((strictChains X (m + 1)).ι ≫ chainSpace.init X m) ≤
      strictChains X m := by
    rintro n _ ⟨c, rfl⟩ i
    exact c.2 i.castSucc
  refine ⟨SSet.Subcomplex.lift _ hr, SSet.Subcomplex.lift_ι _ hr,
    .of_forall_isPullback_app fun n ↦ ?_⟩
  have ev : ∀ (k : Fin 2) (e : (X _⦋1⦌).obj n), (pathSpace.ev _ k).app n
      ((X.δ 0 ≫ pathSpace.const _).app n e) = (X.δ 0).app n e := fun k e ↦ by
    rw [← NatTrans.comp_app_apply, Category.assoc, pathSpace.const_ev, Category.comp_id]
  rw [Limits.Types.isPullback_iff]
  refine ⟨?_, ?_, ?_⟩
  · refine ConcreteCategory.hom_ext _ _ fun c ↦ ?_
    have h := ArrowChain.path_end c.1 (Fin.last m)
    rw [c.2 (Fin.last m), ev] at h
    exact h.symm
  · rintro ⟨c, hc⟩ ⟨d, hd⟩ ⟨h, h'⟩
    have h₁ : ArrowChain.init c = ArrowChain.init d := congrArg Subtype.val h'
    have ha : ArrowChain.arrow c = ArrowChain.arrow d :=
      funext (Fin.lastCases h (congrFun (congrArg ArrowChain.arrow h₁)))
    exact Subtype.ext (ArrowChain.ext ha (funext fun i ↦ by rw [hc i, hd i, ha]))
  · rintro e ⟨c, hc⟩ h
    refine ⟨⟨ArrowChain.snoc c e ((X.δ 0 ≫ pathSpace.const _).app n
      (ArrowChain.arrow c (Fin.last m))) (ev 0 _) ((ev 1 _).trans h.symm), ?_⟩, ?_, ?_⟩
    · have ha := fun i : Fin (m + 1) ↦
        Fin.snoc_castSucc (α := fun _ ↦ (X _⦋1⦌).obj n) e (ArrowChain.arrow c) i
      refine Fin.lastCases ?_ fun i ↦ ?_
      · exact (Fin.snoc_last (α := fun _ ↦ (pathSpace (X _⦋0⦌)).obj n) _ _).trans
          (congrArg _ (ha _).symm)
      · exact (Fin.snoc_castSucc (α := fun _ ↦ (pathSpace (X _⦋0⦌)).obj n) _ _ _).trans
          ((hc i).trans (congrArg _ (ha _).symm))
    · exact Fin.snoc_last (α := fun _ ↦ (X _⦋1⦌).obj n) _ _
    · refine Subtype.ext (ArrowChain.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_))
      · exact Fin.snoc_castSucc (α := fun _ ↦ (X _⦋1⦌).obj n) _ _ _
      · exact Fin.snoc_castSucc (α := fun _ ↦ (pathSpace (X _⦋0⦌)).obj n) _ _ _

open HomotopicalAlgebra SSet.modelCategoryQuillen in
/-- When the source map `X₁ ⟶ X₀` is a Kan fibration of Kan complexes, as for a Reedy fibrant
simplicial space, the fibre product `X₁ ×_{X₀} ⋯ ×_{X₀} X₁` is included in the space of chains by a
weak equivalence. -/
theorem isWeakEquivalence_strict [Fibration (X.δ (1 : Fin 2))] [SSet.KanComplex (X _⦋0⦌)] :
    SSet.KanComplex (strictChains X m : SSet.{u}) ∧ SSet.KanComplex (chainSpace X m) ∧
      IsWeakEquivalence (strictChains X m).ι := by
  have : SSet.KanComplex (X _⦋1⦌) := isFibrant_of_fibration (X.δ (1 : Fin 2))
  induction m with
  | zero =>
    have := isIso_segalMap_zero X
    have h₂ : SSet.KanComplex (chainSpace X 0) :=
      @kanComplex_of_isIso _ _ (inv (segalMap X 0)) _ ‹SSet.KanComplex (X _⦋1⦌)›
    have h : strictChains X 0 = ⊤ := by
      ext n c
      exact iff_of_true (fun i ↦ i.elim0) trivial
    have : IsIso (strictChains X 0).ι := by
      rw [h]
      infer_instance
    exact ⟨kanComplex_of_isIso (strictChains X 0).ι, h₂, isWeakEquivalence_of_isIso _⟩
  | succ m ih =>
    obtain ⟨h₁, h₂, h₃⟩ := ih
    obtain ⟨q, hq, sq⟩ := exists_isPullback_strictChains X m
    have := chainSpace.isIso_toHoPullback X m
    have : Fibration q := fibration_of_isPullback sq
    have h : (strictChains X (m + 1)).ι ≫ chainSpace.toHoPullback X m =
        hoPullback.lift sq.w.symm ≫ hoPullback.map (strictChains X m).ι (𝟙 _) (𝟙 _)
          (Category.comp_id _) (by simp) := by
      have hp : (strictChains X (m + 1)).ι ≫ chainSpace.lastPath X m =
          (strictChains X (m + 1)).ι ≫ chainSpace.init X m ≫ chainSpace.target X m ≫
            pathSpace.const _ := by
        ext n c
        exact c.2 (Fin.last m)
      refine hoPullback.hom_ext ?_ ?_ ?_
      · simp [hq]
      · simp
      · rw [Category.assoc, chainSpace.toHoPullback_path, hp]
        simp [reassoc_of% hq]
    have hK : SSet.KanComplex (hoPullback (chainSpace.target X m) (X.δ 1)) :=
      kanComplex_hoPullback _ _
    refine ⟨isFibrant_of_fibration q, kanComplex_of_isIso (chainSpace.toHoPullback X m), ?_⟩
    refine .of_comp_right (isWeakEquivalence_of_isIso (chainSpace.toHoPullback X m)) ?_
    rw [h]
    exact (isWeakEquivalence_hoPullback_lift_of_isPullback sq).comp
      (isWeakEquivalence_hoPullback_map h₃ (isWeakEquivalence_id _) _ _)

end Published2.ChainSpaceSanity
