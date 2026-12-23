/-
Genus one with a rim: two signs decide conjugacy.
-/
import Canon.Lemmas.FundamentalGroup.CircleFreeLoop
import Canon.Lemmas.FundamentalGroup.MapOfEqHomotopy
import Canon.Other.Proofs.Lemmas.Skein.LoopClass
import Canon.Surface.ConjugacyProblem.Proofs.Double.Criterion
import Canon.Surface.ConjugacyProblem.Proofs.Double.ImageWords
import Canon.Surface.ConjugacyProblem.Proofs.Small.AnnulusClasses
import Canon.Surface.ConjugacyProblem.Proofs.Small.AnnulusSpace

/-!
# Genus one with a rim

The surface is an annulus, so its group of mapping classes is given by two signs and is abelian.
Whether the first circle of the rim keeps its class in the double reads the sign of the circle,
and whether it is carried to itself reads the sign of the interval.

* `annulusInvariants`, `computable_annulusInvariants`: the two answers of the program.
* `isConj_iff_annulusInvariants`: they decide conjugacy.

This file contains lemmas and auxiliary definitions only.
-/

open Set Function Topology Homeomorph Manifold3 PLEncoding Canon
open Canon.CharacterVariety.CharacterRigidity (SurfaceGroup)
open scoped unitInterval Real

namespace NormalSurfaces.Conjugacy

/-- Whether the first circle of the rim keeps its class in the double, and whether its first
label goes to one of its labels. -/
def annulusInvariants (A : ℕ → GenWord → Bool) (c : ℕ × List (List ℕ)) (z : DoubleCert)
    (e : List (List ℕ) × List (List ℕ) × List (List ℕ)) : Bool × Bool :=
  let v := (doubleState c z e).2.getD 0 []
  let l := z.2.2.1.getD 0 []
  (sameVal A 1 (substWord ((doubleState c z e).1.getD 0 []) v) v,
    hasLabel l (imageLabel e (l.getD 0 0)))

section Program

open Computable

variable {α : Type*} [Primcodable α]

/-- **The two answers are computable.** -/
theorem computable_annulusInvariants {A : ℕ → GenWord → Bool} (hA : Computable₂ A)
    {c : α → ℕ × List (List ℕ)} {z : α → DoubleCert}
    {e : α → List (List ℕ) × List (List ℕ) × List (List ℕ)} (hc : Computable c)
    (hz : Computable z) (he : Computable e) :
    Computable fun x => annulusInvariants A (c x) (z x) (e x) := by
  have hs := computable_doubleState hc hz he
  have hv := computable_getD [] (snd.comp hs) (const 0)
  have hl := computable_getD [] (fst.comp (snd.comp (snd.comp hz))) (const 0)
  have ha := computable_getD 0 hl (const 0)
  have hw := primrec_edgeWalk.to_comp.comp (he.pair (ha.pair ha))
  have hi : Computable fun x => imageLabel (e x) (((z x).2.2.1.getD 0 []).getD 0 0) :=
    (computable_getD 0 hw (const 0)).of_eq fun x => by
      simp [imageLabel, List.headD_eq_head?_getD, List.head?_eq_getElem?,
        List.getD_eq_getElem?_getD]
  exact (computable_sameVal hA (const 1)
    (computable_substWord (computable_getD [] (fst.comp hs) (const 0)) hv) hv).pair
    (computable_hasLabel hl hi)

end Program

section Loops

variable {D : Type*} [TopologicalSpace D] {x₀ : D} {g g' : FundamentalGroup D x₀}

/-- Along a map to the circle a class goes to the degree of a loop that represents it. -/
private theorem fundamentalGroupEquiv_of_loopRepresents (P : C(D, Circle)) {d : C(Circle, D)}
    (h : LoopRepresents (fun t => d (Circle.exp (2 * π * t))) g) :
    Circle.fundamentalGroupEquiv (P x₀) (FundamentalGroup.mapOfEq P rfl g) =
      Multiplicative.ofAdd (Circle.degree (P.comp d)) := by
  let r : Path (P.comp d 1) (P x₀) := PathConnectedSpace.somePath _ _
  have h' := (LoopRepresents.of_curveClass (P.comp d)).mulEquivOfPath r
  have e := MonoidHom.map_isConj (Circle.fundamentalGroupEquiv (P x₀)).toMonoidHom
    ((h.mapOfEq P rfl).isConj h')
  rw [isConj_iff_eq] at e
  refine e.trans ((Circle.fundamentalGroupEquiv_mulEquivOfPath r _).trans ?_)
  exact Circle.fundamentalGroupEquiv_circleClass (P.comp d)

/-- In an abelian group homotopic loops represent one element. -/
private theorem eq_of_homotopic [PathConnectedSpace D]
    (hcomm : ∀ a b : FundamentalGroup D x₀, a * b = b * a) {d d' : C(Circle, D)}
    (hd : d.Homotopic d') (h : LoopRepresents (fun t => d (Circle.exp (2 * π * t))) g)
    (h' : LoopRepresents (fun t => d' (Circle.exp (2 * π * t))) g') : g = g' := by
  obtain ⟨H⟩ := hd
  let r : Path x₀ (d' 1) := PathConnectedSpace.somePath _ _
  set Φ := FundamentalGroup.fundamentalGroupMulEquivOfPath r
  have h1 := (LoopRepresents.of_curveClass d).mulEquivOfPath (H.evalAt 1)
  have e1 : IsConj (Φ g) (curveClass d') := by
    rw [show curveClass d' = FundamentalGroup.fundamentalGroupMulEquivOfPath (H.evalAt 1)
      (curveClass d) from FundamentalGroup.map_eq_mulEquivOfPath_of_homotopy H 1 _]
    exact (h.mulEquivOfPath r).isConj h1
  have e2 := (h'.mulEquivOfPath r).isConj (LoopRepresents.of_curveClass d')
  have e3 := MonoidHom.map_isConj Φ.symm.toMonoidHom (e1.trans e2.symm)
  simp only [MulEquiv.coe_toMonoidHom, Φ, MulEquiv.symm_apply_apply] at e3
  obtain ⟨w, hw⟩ := isConj_iff.1 e3
  rwa [hcomm w g, mul_inv_cancel_right] at hw

end Loops

variable {A : ℕ → GenWord → Bool} {c : ℕ × List (List ℕ)} {z : DoubleCert}

/-- A model homeomorphism read on the surface. -/
private noncomputable def surfaceModel (h : tetrahedraSpace c ≃ₜ Circle × I) (a b : Bool) :
    tetrahedraSpace c ≃ₜ tetrahedraSpace c :=
  h.trans ((annulusModel a b).trans h.symm)

/-- Every class is that of a model. -/
private theorem exists_surfaceModel_mk_eq (h : tetrahedraSpace c ≃ₜ Circle × I)
    (f : tetrahedraSpace c ≃ₜ tetrahedraSpace c) :
    ∃ a b, MappingClassGroup.mk f = MappingClassGroup.mk (surfaceModel h a b) := by
  obtain ⟨a, b, e⟩ := exists_annulusModel_mk_eq (h.symm.trans (f.trans h))
  refine ⟨a, b, ?_⟩
  convert mk_congr h.symm e using 2 <;> ext x <;> simp [surfaceModel]

/-- The models commute. -/
private theorem surfaceModel_comm (h : tetrahedraSpace c ≃ₜ Circle × I) (a b a' b' : Bool) :
    Commute (MappingClassGroup.mk (surfaceModel h a b))
      (MappingClassGroup.mk (surfaceModel h a' b')) := by
  show QuotientGroup.mk' _ _ * QuotientGroup.mk' _ _ =
    QuotientGroup.mk' _ _ * QuotientGroup.mk' _ _
  rw [← map_mul, ← map_mul]
  refine congrArg _ (Subtype.ext (Homeomorph.ext fun x => h.injective ?_))
  simp [surfaceModel, annulusModel_apply]
  cases a <;> cases b <;> cases a' <;> cases b' <;> simp

/-- A homeomorphism keeps the two ends of the annulus apart. -/
private theorem snd_eq_zero_or_one (h : tetrahedraSpace c ≃ₜ Circle × I)
    {x : tetrahedraSpace c} (hx : x ∈ TopManifold.boundary 2 (tetrahedraSpace c)) :
    (h x).2 = 0 ∨ (h x).2 = 1 := by
  have := (TopManifold.image_boundary (n := 2) h).subset (mem_image_of_mem h hx)
  rwa [TopManifold.boundary_circle_prod_unitInterval] at this

/-- A continuous map to the ends of the interval from a connected space is constant. -/
private theorem eq_of_mem_ends {T : Type*} [TopologicalSpace T] [PreconnectedSpace T]
    (φ : C(T, I)) (hφ : ∀ t, φ t = 0 ∨ φ t = 1) (s t : T) : φ s = φ t := by
  have h01 : IsTotallyDisconnected ({0, 1} : Set I) :=
    (Set.toFinite _).countable.isTotallyDisconnected
  exact h01 _ (range_subset_iff.2 fun t => (hφ t).imp id id)
    (isPreconnected_range φ.continuous) (mem_range_self s) (mem_range_self t)

/-- The letters of the first word of the rim are generators. -/
private theorem letter_lt_of_mem_rimWord (hzm : checksMarking A c z = true)
    (hzc : checksCycles c z = true) (hrim : rimPairs c ≠ [])
    (e : List (List ℕ) × List (List ℕ) × List (List ℕ)) :
    ∀ p ∈ (doubleState c z e).2.getD 0 [], p.1 < 2 * z.1.1 := by
  let j₀ : Fin z.2.2.1.length := ⟨0, length_pos_of_rimPairs hzc hrim⟩
  intro p hp
  simp only [checksMarking, respectsSteps, Bool.and_eq_true, List.all_eq_true,
    decide_eq_true_eq] at hzm
  have hl : z.2.2.1.getD 0 [] ∈ z.2.2.1 := by
    simp [List.getD_eq_getElem?_getD, length_pos_of_rimPairs hzc hrim]
  simp only [doubleState, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_eq_getElem (length_pos_of_rimPairs hzc hrim), Option.map_some,
    Option.getD_some, stepsImage, List.mem_flatMap, cycleSteps, List.mem_map,
    List.mem_range] at hp
  obtain ⟨s, ⟨k, hk, rfl⟩, hp⟩ := hp
  refine hzm.1.1.1.2.1.1 _ (mem_allSteps.2 ?_) _ hp
  simpa [j₀, List.getD_eq_getElem?_getD, length_pos_of_rimPairs hzc hrim] using
    inCommonFace_of_isRimPair ((isRimCycle_getD hzc j₀).2.2 k (by
      simpa [j₀, List.getD_eq_getElem?_getD, length_pos_of_rimPairs hzc hrim] using hk))

/-- **The first label goes to a label of the first circle exactly when the map keeps the circle at
that label on it.** -/
private theorem hasLabel_imageLabel_iff (hc : IsListedSurface c) (hzc : checksCycles c z = true)
    (hrim : rimPairs c ≠ []) {e : List (List ℕ) × List (List ℕ) × List (List ℕ)}
    {f : tetrahedraSpace c ≃ₜ tetrahedraSpace c} (hf : IsEncodingOf c e f) :
    hasLabel (z.2.2.1.getD 0 []) (imageLabel e ((z.2.2.1.getD 0 []).getD 0 0)) = true ↔
      f (rimCircle hzc ⟨0, length_pos_of_rimPairs hzc hrim⟩ 1) ∈
        range (rimCircle hzc ⟨0, length_pos_of_rimPairs hzc hrim⟩) := by
  have hM := hc.1
  have hbd := iUnion_range_rimCircle_eq_boundary hM hzc hrim
  let j₀ : Fin z.2.2.1.length := ⟨0, length_pos_of_rimPairs hzc hrim⟩
  set γ₀ := rimCircle hzc j₀
  set l := z.2.2.1.getD 0 []
  have hcyc : IsRimCycle c l := isRimCycle_getD hzc j₀
  have h3 := hcyc.1
  have hp : (γ₀ 1 : Fin (c.1 + 1) → ℝ) = labelPoint c.1 (l.getD 0 0) := by
    have e0 := cycleCircle_exp hcyc 0
    have e1 := cyclePoint_coe (c := c) h3 (show 0 < l.length by omega) le_rfl zero_le_one
    simp at e0 e1
    exact e0.trans e1
  have hface : inCommonFace c (l.getD 0 0) (l.getD 0 0) = true :=
    (inCommonFace_self (inCommonFace_of_isRimPair (hcyc.2.2 0 (by omega)))).1
  obtain ⟨k, hk, hne, -⟩ := exists_face_imageLabel hf hface (γ₀ 1) hp
  have hfbd : f (γ₀ 1) ∈ TopManifold.boundary 2 (tetrahedraSpace c) :=
    (TopManifold.image_boundary (n := 2) f).subset
      (mem_image_of_mem _ (hbd ▸ mem_iUnion.2 ⟨j₀, mem_range_self 1⟩))
  simp only [hasLabel, List.any_eq_true, decide_eq_true_eq, exists_eq_right, ← hk]
  constructor
  · intro hkl
    obtain ⟨j, u, hu⟩ := mem_iUnion.1 (hbd.superset hfbd)
    rw [← hu] at hne
    have hkj : (k : ℕ) ∈ z.2.2.1.getD j [] := mem_of_cyclePoint_ne_zero hne
    obtain rfl : j = j₀ := by
      by_contra hjne
      have hj0 : 0 < z.2.2.1.length := length_pos_of_rimPairs hzc hrim
      simp only [checksCycles, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq,
        List.mem_range, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at hzc
      simp only [l, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem j.2,
        List.getElem?_eq_getElem hj0, Option.getD_some] at hkj hkl
      exact List.pairwise_iff_getElem.1
        (List.nodup_flatten.1 (nodup_flatten_of_checks hzc.1.2)).2 0 j hj0 j.2
        (Nat.pos_of_ne_zero fun e => hjne (Fin.ext e)) hkl hkj
    rw [← hu]
    exact mem_range_self u
  · intro hi'
    obtain ⟨u, hu⟩ := hi'
    rw [← hu] at hne
    exact mem_of_cyclePoint_ne_zero hne

/-- **The word of the first circle keeps its value exactly when the circle keeps its direction.** -/
private theorem sameVal_rimWord_eq (hA : IsWordTest A) (hc : IsListedSurface c)
    (hzm : checksMarking A c z = true) (hzc : checksCycles c z = true) (hG : z.1.1 = 1)
    (hrim : rimPairs c ≠ []) (h : tetrahedraSpace c ≃ₜ Circle × I)
    {e : List (List ℕ) × List (List ℕ) × List (List ℕ)}
    {f : tetrahedraSpace c ≃ₜ tetrahedraSpace c} (hf : IsEncodingOf c e f) {a b : Bool}
    {θ : C(Circle, Circle)} (hθ : Injective θ) {i : I}
    (hval : ∀ u, h (rimCircle hzc ⟨0, length_pos_of_rimPairs hzc hrim⟩ u) = (θ u, i))
    (hH : (f : C(tetrahedraSpace c, tetrahedraSpace c)).Homotopic
      (surfaceModel h a b : C(tetrahedraSpace c, tetrahedraSpace c))) :
    sameVal A 1 (substWord ((doubleState c z e).1.getD 0 []) ((doubleState c z e).2.getD 0 []))
      ((doubleState c z e).2.getD 0 []) = !a := by
  classical
  have hD := isOfType_of_checksMarking hA hc hzm
  have := pathConnectedSpace_listedDouble hD
  have hD1 : Surface.IsOfType (ListedDouble c) 1 0 0 := by rwa [hG] at hD
  have hj := isGluedDouble_sideEmb hc.1 hrim
  let j₀ : Fin z.2.2.1.length := ⟨0, length_pos_of_rimPairs hzc hrim⟩
  set γ₀ := rimCircle hzc j₀
  have hmodel : ∀ u, h (surfaceModel h a b (γ₀ u)) =
      (bif a then (θ u)⁻¹ else θ u, bif b then σ i else i) := fun u => by
    simp [surfaceModel, annulusModel_apply, hval]
  obtain ⟨μ, hμ⟩ := exists_marking hA hzm
  obtain ⟨F, hF1, hF2⟩ := exists_homeomorph_double hj f
  have hF : ∀ k x, F (sideEmb c k x) = sideEmb c k (f x) := fun k x => by
    cases k
    exacts [hF1 x, hF2 x]
  obtain ⟨γ, hrep⟩ := exists_mulAut_doubleState hA hzm μ hμ hf hF
  set v := (doubleState c z e).2.getD 0 []
  have hrim0 := loopRepresents_rimCircle hzc μ hμ e j₀
  set g := (μ (surfaceVal z.1.1 v)).unop
  have hrim' : LoopRepresents (fun t => sideEmb c false (γ₀ (Circle.exp (2 * π * t)))) g := hrim0
  set g' := FundamentalGroup.fundamentalGroupMulEquivOfPath γ
    (FundamentalGroup.mapOfEq (F : C(ListedDouble c, ListedDouble c)) rfl g)
  let d : C(Circle, ListedDouble c) := (sideEmb c false).comp γ₀
  let d' : C(Circle, ListedDouble c) :=
    (sideEmb c false).comp ((f : C(tetrahedraSpace c, tetrahedraSpace c)).comp γ₀)
  have hg : LoopRepresents (fun t => d (Circle.exp (2 * π * t))) g := hrim'
  have hg' : LoopRepresents (fun t => d' (Circle.exp (2 * π * t))) g' := by
    have := (hrim'.mapOfEq (F : C(ListedDouble c, ListedDouble c)) rfl).mulEquivOfPath γ
    simpa [comp_def, d', hF] using this
  have hv := letter_lt_of_mem_rimWord hzm hzc hrim e
  have hiff : sameVal A z.1.1 (substWord ((doubleState c z e).1.getD 0 []) v) v = true ↔
      g' = g := by
    rw [sameVal_iff hA, surfaceVal_substWord hrep v hv, ← μ.injective.eq_iff,
      ← MulOpposite.unop_injective.eq_iff]
    show (μ (μ.symm (F.mulAutFundamentalGroup γ (μ (surfaceVal z.1.1 v))))).unop = _ ↔ _
    rw [MulEquiv.apply_symm_apply, show (F.mulAutFundamentalGroup γ
      (μ (surfaceVal z.1.1 v))).unop = g' by
        simp only [g', g, FundamentalGroup.mapOfEq_rfl_apply]
        rfl]
  obtain ⟨q, hq, -⟩ := exists_fold hj
  let P : C(ListedDouble c, Circle) :=
    ((⟨Prod.fst, continuous_fst⟩ : C(Circle × I, Circle)).comp
      (h : C(tetrahedraSpace c, Circle × I))).comp q
  let m : C(Circle, tetrahedraSpace c) :=
    (surfaceModel h a b : C(tetrahedraSpace c, tetrahedraSpace c)).comp γ₀
  have hfm : ((f : C(tetrahedraSpace c, tetrahedraSpace c)).comp γ₀).Homotopic m :=
    (ContinuousMap.Homotopic.comp hH (.refl γ₀))
  have hd' : d'.Homotopic ((sideEmb c false).comp m) := ContinuousMap.Homotopic.comp (.refl _) hfm
  have hPd : P.comp d = θ := ContinuousMap.ext fun u => by simp [P, d, hq, hval]
  have hPm : P.comp ((sideEmb c false).comp m) =
      (bif a then (Circle.zpowMap (-1)).comp θ else θ) := ContinuousMap.ext fun u => by
    have := congrArg Prod.fst (hmodel u)
    cases a <;> simp_all [P, m, Circle.zpowMap]
  have hdeg : Circle.degree θ ≠ 0 := by
    rcases Circle.degree_eq_one_or_neg_one_of_injective θ hθ with e | e <;> simp [e]
  cases a
  · show sameVal A 1 _ _ = true
    rw [← hG, hiff]
    refine (eq_of_homotopic (fun x y => mul_comm_of_isOfType_one hD1 _ x y) (d := d)
      (d' := d') ?_ hg hg').symm
    refine (ContinuousMap.Homotopic.trans hd'
      (ContinuousMap.Homotopic.comp (.refl _) ?_)).symm
    have hconj : m = (h.symm : C(Circle × I, tetrahedraSpace c)).comp
        (θ.prodMk (.const _ (bif b then σ i else i))) := ContinuousMap.ext fun u =>
      h.injective (by simpa [m] using hmodel u)
    have hγ₀ : γ₀ = (h.symm : C(Circle × I, tetrahedraSpace c)).comp
        (θ.prodMk (.const _ i)) := ContinuousMap.ext fun u =>
      h.injective (by simpa using hval u)
    rw [hconj, hγ₀]
    refine .comp (.refl _) (.prodMk (.refl θ) ?_)
    have : PathConnectedSpace I := isPathConnected_iff_pathConnectedSpace.1
      ((convex_Icc (0 : ℝ) 1).isPathConnected ⟨0, unitInterval.zero_mem⟩)
    exact (ContinuousMap.homotopic_const_iff (Y := Circle)).2
      (PathConnectedSpace.joined _ _)
  · show sameVal A 1 _ _ = false
    rw [← hG, Bool.eq_false_iff, Ne, hiff]
    intro e'
    have e1 := fundamentalGroupEquiv_of_loopRepresents P hg
    have e2 := fundamentalGroupEquiv_of_loopRepresents P hg'
    rw [e', e1, Multiplicative.ofAdd.injective.eq_iff, hPd,
      Circle.degree_eq_of_homotopic (ContinuousMap.Homotopic.comp (.refl P) hd'), hPm] at e2
    rw [cond_true, Circle.degree_comp,
      show Circle.degree (Circle.zpowMap (-1)) = -1 from Circle.degree_zpow (-1)] at e2
    omega

/-- The answers for a map in the class of a model are the opposites of the signs of the model. -/
private theorem annulusInvariants_eq (hA : IsWordTest A) (hc : IsListedSurface c)
    (hz : checksDouble A c z = true) (hG : z.1.1 = 1) (hrim : rimPairs c ≠ [])
    (h : tetrahedraSpace c ≃ₜ Circle × I) {e : List (List ℕ) × List (List ℕ) × List (List ℕ)}
    {f : tetrahedraSpace c ≃ₜ tetrahedraSpace c} (hf : IsEncodingOf c e f) {a b : Bool}
    (hab : MappingClassGroup.mk f = MappingClassGroup.mk (surfaceModel h a b)) :
    annulusInvariants A c z e = (!a, !b) := by
  simp only [checksDouble, Bool.and_eq_true] at hz
  obtain ⟨hzm, hzc⟩ := hz
  let j₀ : Fin z.2.2.1.length := ⟨0, length_pos_of_rimPairs hzc hrim⟩
  set γ₀ := rimCircle hzc j₀
  -- the first circle in the annulus
  have hmem : ∀ u, γ₀ u ∈ TopManifold.boundary 2 (tetrahedraSpace c) := fun u =>
    iUnion_range_rimCircle_eq_boundary hc.1 hzc hrim ▸ mem_iUnion.2 ⟨j₀, mem_range_self u⟩
  set i := (h (γ₀ 1)).2 with hi_def
  have hi : i = 0 ∨ i = 1 := snd_eq_zero_or_one h (hmem 1)
  have hγ : ∀ u, (h (γ₀ u)).2 = i := fun u => eq_of_mem_ends
    ⟨fun u => (h (γ₀ u)).2, by fun_prop⟩ (fun u => snd_eq_zero_or_one h (hmem u)) u 1
  let θ : C(Circle, Circle) := ⟨fun u => (h (γ₀ u)).1, by fun_prop⟩
  have hval : ∀ u, h (γ₀ u) = (θ u, i) := fun u => Prod.ext rfl (hγ u)
  have hθ : Injective θ := fun u v e => injective_rimCircle hzc j₀
    (h.injective ((hval u).trans ((congrArg (·, i) e).trans (hval v).symm)))
  have hrange : ∀ x, (h x).2 = i → x ∈ range γ₀ := fun x hx => by
    obtain ⟨u, hu⟩ := Circle.surjective_of_continuous_of_injective θ.continuous hθ (h x).1
    exact ⟨u, h.injective ((hval u).trans (Prod.ext hu hx.symm))⟩
  -- an isotopy to the model
  obtain ⟨K, hK0, hK1, hK⟩ := isotopicThrough_iff.1
    (mk_eq_mk_iff_isotopicThrough.1 (hab : (QuotientGroup.mk _ : MappingClassGroup _) = _))
  let H : ContinuousMap.Homotopy (f : C(tetrahedraSpace c, tetrahedraSpace c))
      (surfaceModel h a b : C(tetrahedraSpace c, tetrahedraSpace c)) := ⟨K, hK0, hK1⟩
  refine Prod.ext (sameVal_rimWord_eq hA hc hzm hzc hG hrim h hf hθ hval ⟨H⟩) ?_
  -- whether the circle goes to itself
  have hlab : hasLabel (z.2.2.1.getD 0 []) (imageLabel e ((z.2.2.1.getD 0 []).getD 0 0)) = true ↔
      (h (f (γ₀ 1))).2 = i := (hasLabel_imageLabel_iff hc hzc hrim hf).trans
    ⟨fun ⟨u, hu⟩ => by rw [← hu]; exact hγ u, hrange _⟩
  have hsnd : (h (f (γ₀ 1))).2 = bif b then σ i else i := by
    have := eq_of_mem_ends ⟨fun t => (h (K (t, γ₀ 1))).2, by fun_prop⟩ (fun t => by
      obtain ⟨k, -, hk⟩ := hK t
      show (h (K (t, γ₀ 1))).2 = 0 ∨ (h (K (t, γ₀ 1))).2 = 1
      rw [← hk]
      exact snd_eq_zero_or_one h ((TopManifold.image_boundary (n := 2) k).subset
        (mem_image_of_mem _ (hmem 1)))) 0 1
    simpa [hK0, hK1, surfaceModel, annulusModel_apply, hval] using this
  show hasLabel _ _ = !b
  rw [Bool.eq_iff_iff, hlab, hsnd]
  cases b
  · simp
  · rcases hi with e | e <;> simp [e]

/-- **Genus one with a rim.**  Two encoded homeomorphisms are conjugate exactly when their
answers agree. -/
theorem isConj_iff_annulusInvariants (hA : IsWordTest A) (hc : IsListedSurface c)
    (hz : checksDouble A c z = true)
    {ef eg : List (List ℕ) × List (List ℕ) × List (List ℕ)}
    {f g : tetrahedraSpace c ≃ₜ tetrahedraSpace c} (hf : IsEncodingOf c ef f)
    (hg : IsEncodingOf c eg g) (hG : z.1.1 = 1) (hrim : rimPairs c ≠ []) :
    IsConj (MappingClassGroup.mk f) (MappingClassGroup.mk g) ↔
      annulusInvariants A c z ef = annulusInvariants A c z eg := by
  obtain ⟨h⟩ := nonempty_homeomorph_annulus hA hc hz hG hrim
  obtain ⟨a, b, hab⟩ := exists_surfaceModel_mk_eq h f
  obtain ⟨a', b', hab'⟩ := exists_surfaceModel_mk_eq h g
  constructor
  · intro hconj
    obtain ⟨w, hu⟩ := isConj_iff.1 hconj
    obtain ⟨⟨k, _⟩, rfl⟩ := QuotientGroup.mk'_surjective _ w
    obtain ⟨x, y, hk⟩ := exists_surfaceModel_mk_eq h k
    rw [show QuotientGroup.mk' _ _ = MappingClassGroup.mk k from rfl, hk, hab,
      (surfaceModel_comm h x y a b).eq, mul_inv_cancel_right, hab'] at hu
    rw [annulusInvariants_eq hA hc hz hG hrim h hf hab,
      annulusInvariants_eq hA hc hz hG hrim h hg (hab'.trans hu.symm)]
  · intro e
    rw [annulusInvariants_eq hA hc hz hG hrim h hf hab,
      annulusInvariants_eq hA hc hz hG hrim h hg hab', Prod.mk.injEq] at e
    obtain ⟨ea, eb⟩ := e
    rw [hab, hab', Bool.not_inj ea, Bool.not_inj eb]

end NormalSurfaces.Conjugacy
