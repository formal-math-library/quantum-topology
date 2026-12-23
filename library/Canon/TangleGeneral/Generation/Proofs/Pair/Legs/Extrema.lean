import Canon.Other.Proofs.Lemmas.HigherCategory.WeakEquivalence.OverPoints
import Canon.TangleGeneral.Generation.Proofs.Pair.Curves
import Canon.TangleGeneral.Generation.Proofs.PathBoundary

/-!
# The forms of a pair with only extrema

A form of a pair whose least slope vanishes somewhere has a horizontal point there which is no
extremum, and the sign of a least slope which vanishes nowhere is constant. So the forms with only
extrema are those with negative and those with positive least slopes, and no family has both. A
map from the two ends of paths into such forms of a slot is thus a weak equivalence when it is
one from each end to the forms of its sign.

## Main definitions

* `TangleGeneral.Generation.slotEnd`: the forms of one sign among those with only extrema.

## Main results

* `TangleGeneral.Generation.pairPart_inf_maximaCurves`: the forms with only extrema.
* `TangleGeneral.Generation.isWeakEquivalence_of_ends`: a map from the ends, one end at a time.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Set Filter HigherBord HigherTangle
open scoped ContDiff Topology

noncomputable section

namespace TangleGeneral.Generation

variable {k : ℕ}

namespace PairArc.IsFormOf

variable {l : ℕ} {kk : Fin (k + 1) → ℕ} {A A' : PairArc k l} {σ : MarkedSimplex kk l}
  {c c' : ∀ i, Fin (kk i)} (hA : A.IsFormOf σ c)
include hA

/-- With only extrema the least slopes do not vanish. -/
theorem deriv_height_zero_ne (h : σ.HasPoints extremumPoint) (s : ExtSimplex l) :
    deriv (A.height s) 0 ≠ 0 := fun e ↦ by
  let x : Total 0 (k + 1) l := (0, A.path (0, s.1), s)
  have h0 : (0 : ℝ) ∈ A.boxTimes σ x.2.2 := hA.zero_mem_boxTimes s
  have hx : x ∈ σ.M := hA.mem_of_mem_boxTimes s h0
  obtain ⟨hγ, hd⟩ := hA.isCurveAt (x := x) h0 rfl
  have hT := A.isOpen_times s
  have hlast : A.velocity s 0 (Fin.last k) = 0 :=
    (A.hasDerivAt_path (A.zero_mem s) (Fin.last k)).deriv.symm.trans e
  have hh : IsHorizontal σ.M x := fun u hu ↦ by
    rw [verticalSpace_eq_span σ.toPBordSimplex hx hγ.mem_verticalSpace
      fun e' ↦ hγ.deriv_ne_zero (congrArg Prod.snd e')] at hu
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hu
    change a * deriv (fun t ↦ A.path (0 + t, x.2.2.1)) 0 (Fin.last k) = 0
    rw [hd, show A.velocity x.2.2 0 (Fin.last k) = 0 from hlast, mul_zero]
  have h2 : heightDeriv (fun t ↦ A.path (0 + t, s.1)) 2 = 0 := by
    simp only [zero_add]
    change iteratedDeriv 2 (A.height s) 0 = 0
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    refine IsLocalMin.deriv_eq_zero (f := deriv (A.height s)) ?_
    refine eventually_of_mem (hT.mem_nhds (A.zero_mem s)) fun u hu ↦ ?_
    rcases eq_or_ne u 0 with rfl | hu0
    · exact le_rfl
    · exact ((hA.profile s).deriv_zero_lt hT (A.ordConnected s) (A.zero_mem s) hu hu0).le
  rcases h x hx hh with hm | hm
  · exact (hm.pos σ.toPBordSimplex hx hγ).ne' h2
  · exact ((hm.neg σ.toPBordSimplex hx hγ).1).ne h2

/-- With only extrema the least slopes have one sign. -/
theorem deriv_height_zero_sign (h : σ.HasPoints extremumPoint) :
    (∀ s : ExtSimplex l, deriv (A.height s) 0 < 0) ∨
      ∀ s : ExtSimplex l, 0 < deriv (A.height s) 0 := by
  have hc : Continuous fun s : ExtSimplex l ↦ deriv (A.height s) 0 := by
    have hd : ContinuousOn (fun q ↦ fderiv ℝ A.path q (1, 0)) A.domain :=
      (A.smooth.fderiv_of_isOpen (m := ∞) A.isOpen_domain le_rfl).continuousOn.clm_apply
        continuousOn_const
    refine ((continuous_apply (Fin.last k)).comp (hd.comp_continuous
      (continuous_const.prodMk continuous_subtype_val) fun s ↦ A.zero_mem s)).congr fun s ↦ ?_
    have hP : HasDerivAt (fun v ↦ A.path (v, s.1)) (fderiv ℝ A.path (0, s.1) (1, 0)) 0 :=
      ((A.smooth.contDiffAt (A.isOpen_domain.mem_nhds (A.zero_mem s))).differentiableAt
        (by simp)).hasFDerivAt.comp_hasDerivAt 0
          ((hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const 0 s.1))
    exact (hasDerivAt_pi.1 hP (Fin.last k)).deriv.symm
  have := ExtSimplex.preconnectedSpace l
  have hne := hA.deriv_height_zero_ne h
  have hcl : IsClopen {s : ExtSimplex l | deriv (A.height s) 0 < 0} := by
    refine ⟨?_, isOpen_lt hc continuous_const⟩
    rw [show {s : ExtSimplex l | deriv (A.height s) 0 < 0} = {s | deriv (A.height s) 0 ≤ 0} from
      Set.ext fun s ↦ by
        simp only [mem_ofPred_eq]
        exact ⟨le_of_lt, fun h ↦ lt_of_le_of_ne h (hne s)⟩]
    exact isClosed_le hc continuous_const
  rcases isClopen_iff.1 hcl with h' | h'
  · exact Or.inr fun s ↦ lt_of_le_of_ne
      (not_lt.1 (Set.eq_empty_iff_forall_notMem.1 h' s)) (hne s).symm
  · exact Or.inl (Set.eq_univ_iff_forall.1 h')

/-- Two forms of a family have least slopes of one sign. -/
theorem exists_deriv_height_zero_eq_mul (hA' : A'.IsFormOf σ c') (s : ExtSimplex l) :
    ∃ a, 0 < a ∧ deriv (A'.height s) 0 = a * deriv (A.height s) 0 := by
  obtain ⟨a, ha, hscale⟩ := hA.exists_scale s hA'
  refine ⟨a, ha, ?_⟩
  have e : A'.height s =ᶠ[𝓝 0] fun u ↦ A.height s (a * u) :=
    eventually_of_mem ((hA'.isOpen_boxTimes s).mem_nhds (hA'.zero_mem_boxTimes s))
      fun u hu ↦ (congrFun (hscale u hu).2 (Fin.last k)).symm
  rw [e.deriv_eq, deriv_comp_mul_left a (A.height s), mul_zero, smul_eq_mul]

end PairArc.IsFormOf

variable {K : (Fin (k + 1) → SimplexCategory)ᵒᵖ} {L : SimplexCategoryᵒᵖ}

/-- No family has a form with negative and one with positive least slopes. -/
theorem notMem_pairPart_pos {z : ((Marked k).obj K).obj L}
    (h : z ∈ (pairPart (Iio 0) K).obj L) : z ∉ (pairPart (Ioi 0) K).obj L :=
  fun ⟨_, A', hA', hJ'⟩ ↦ by
    obtain ⟨_, A, hA, hJ⟩ := h
    obtain ⟨a, ha, e⟩ := hA.exists_deriv_height_zero_eq_mul hA' (ExtSimplex.vertex 0)
    exact (mul_neg_of_pos_of_neg ha (hJ (ExtSimplex.vertex 0))).not_gt (e ▸ hJ' _)

/-- **The forms with only extrema** are those with least slopes of one sign. -/
theorem pairPart_inf_maximaCurves (K : (Fin (k + 1) → SimplexCategory)ᵒᵖ) :
    pairPart univ K ⊓ (maximaCurves k).set K = pairPart (Iio 0) K ⊔ pairPart (Ioi 0) K := by
  refine le_antisymm (fun L z hz ↦ ?_) (sup_le (fun L z hz ↦ ?_) fun L z hz ↦ ?_)
  · obtain ⟨⟨c, A, hA, -⟩, hp⟩ := hz
    exact (PairArc.IsFormOf.deriv_height_zero_sign hA hp).imp (fun h ↦ ⟨c, A, hA, h⟩)
      fun h ↦ ⟨c, A, hA, h⟩
  all_goals
    obtain ⟨c, A, hA, hJ⟩ := hz
    exact ⟨⟨c, A, hA, fun _ ↦ trivial⟩,
      hA.hasPoints_extremumPoint fun s e ↦ by simpa [e] using hJ s⟩

/-- The least slopes at an end: negative at the first and positive at the last. -/
def endSlopes (b : Bool) : Set ℝ :=
  cond b (Ioi 0) (Iio 0)

/-- The forms of either sign have only extrema. -/
theorem pairPart_endSlopes_le (b : Bool) :
    pairPart (endSlopes b) K ≤ pairPart univ K ⊓ (maximaCurves k).set K := by
  rw [pairPart_inf_maximaCurves]
  cases b
  exacts [le_sup_left, le_sup_right]

/-- The slot of a family with a form does not depend on the part it is taken in. -/
theorem pairSlotOf_eq_of_eq {J J' : Set ℝ} (z : (pairPart J K : SSet.{0}).obj L)
    (z' : (pairPart J' K : SSet.{0}).obj L) (e : z.1 = z'.1) :
    (pairSlotOf z).1 = (pairSlotOf z').1 := by
  obtain ⟨z, hz⟩ := z
  obtain ⟨z', hz'⟩ := z'
  obtain rfl : z = z' := e
  obtain ⟨c, A, hA, -⟩ := id hz
  exact (pairSlot_eq ⟨z, hz⟩ hA (ExtSimplex.vertex 0)).trans
    (pairSlot_eq ⟨z, hz'⟩ hA (ExtSimplex.vertex 0)).symm

variable (t : OffBoundary (HigherCat.cellIndex (k + 1) (k + 1)) K)

/-- The slot of the forms with only extrema. -/
abbrev extremaSlot : SSet.{0} :=
  (partSlot (oldSlot (V := maximaCurves k) (fun K ↦ pairPart univ K) (pairSlot univ) K) t :
    SSet.{0})

/-- The forms of one sign at a slot, among those with only extrema. -/
def slotEnd (b : Bool) :
    (partSlot (pairSlot (endSlopes b) K) t : SSet.{0}) ⟶ extremaSlot t :=
  SSet.Subcomplex.lift
    ((partSlot (pairSlot (endSlopes b) K) t).ι ≫
      SSet.Subcomplex.homOfLE (pairPart_endSlopes_le b)) (by
    rintro L _ ⟨z, rfl⟩
    exact Subtype.ext ((pairSlotOf_eq_of_eq (J := univ) ⟨z.1.1, (pairPart_endSlopes_le b L z.1.2).1⟩
      z.1 rfl).trans (congrArg Subtype.val z.2)))

/-- A simplex of the slot is at one end or at the other. -/
theorem not_mem_pos_iff (z : (extremaSlot t).obj L) :
    z.1.1 ∉ (pairPart (Ioi 0) K).obj L ↔ z.1.1 ∈ (pairPart (Iio 0) K).obj L := by
  refine ⟨fun h ↦ ?_, notMem_pairPart_pos⟩
  exact ((pairPart_inf_maximaCurves K).le L z.1.2).resolve_right h

open scoped Classical in
/-- The end of a simplex of the slot of the forms with only extrema. -/
def endSign : extremaSlot t ⟶ Canon.discreteSSet Bool where
  app L := ↾fun z ↦ decide (z.1.1 ∈ (pairPart (Ioi 0) K).obj L)
  naturality L L' f := ConcreteCategory.hom_ext _ _ fun z ↦ by
    change decide (((Marked k).obj K).map f z.1.1 ∈ (pairPart (Ioi 0) K).obj L') =
      decide (z.1.1 ∈ (pairPart (Ioi 0) K).obj L)
    refine decide_eq_decide.2 ⟨fun h ↦ ?_, fun h ↦ (pairPart (Ioi 0) K).map f h⟩
    by_contra hn
    exact notMem_pairPart_pos ((pairPart (Iio 0) K).map f ((not_mem_pos_iff t z).1 hn)) h

/-- **A map from the ends is a weak equivalence end by end.** -/
theorem isWeakEquivalence_of_ends {S : SSet.{0}} (f : (pathEnds S : SSet.{0}) ⟶ extremaSlot t)
    (f' : ∀ b, S ⟶ (partSlot (pairSlot (endSlopes b) K) t : SSet.{0}))
    (h₀ : pathEndZero S ≫ f = f' false ≫ slotEnd t false)
    (h₁ : pathEndOne S ≫ f = f' true ≫ slotEnd t true)
    (hf' : ∀ b, Canon.IsWeakEquivalence (f' b)) : Canon.IsWeakEquivalence f := by
  classical
  have hsign : ∀ b (l : SimplexCategoryᵒᵖ)
      (y : (partSlot (pairSlot (endSlopes b) K) t : SSet.{0}).obj l),
      ((endSign t).app l ((slotEnd t b).app l y) : Bool) = b := fun b l y ↦ by
    change decide (y.1.1 ∈ (pairPart (Ioi 0) K).obj l) = b
    cases b
    · exact decide_eq_false (notMem_pairPart_pos y.1.2)
    · exact decide_eq_true y.1.2
  refine Canon.IsWeakEquivalence.of_overPoints (endSign t)
    (fun b ↦ cond b (pathEndOne S) (pathEndZero S)) (slotEnd t) f'
    (fun b ↦ by cases b; exacts [h₀, h₁]) (fun b l ↦ ⟨?_, ?_⟩) (fun b l ↦ ⟨?_, ?_⟩) hf'
  · cases b <;> exact fun x y e ↦ congrArg (fun z ↦ z.1.1) e
  · have e₀ : ∀ x,
        f.app l ((pathEndZero S).app l x) = (slotEnd t false).app l ((f' false).app l x) :=
      fun x ↦ ConcreteCategory.congr_hom (NatTrans.congr_app h₀ l) x
    have e₁ : ∀ x,
        f.app l ((pathEndOne S).app l x) = (slotEnd t true).app l ((f' true).app l x) :=
      fun x ↦ ConcreteCategory.congr_hom (NatTrans.congr_app h₁ l) x
    ext w
    refine ⟨?_, fun hw ↦ ?_⟩
    · rintro ⟨x, rfl⟩
      cases b
      · exact (congrArg ((endSign t).app l) (e₀ x)).trans (hsign false l _)
      · exact (congrArg ((endSign t).app l) (e₁ x)).trans (hsign true l _)
    · change ((endSign t).app l (f.app l w) : Bool) = b at hw
      rcases pathEnd_cases w with ⟨x, rfl⟩ | ⟨x, rfl⟩
      · obtain rfl : false = b := (hsign false l _).symm.trans
          ((congrArg ((endSign t).app l) (e₀ x)).symm.trans hw)
        exact ⟨x, rfl⟩
      · obtain rfl : true = b := (hsign true l _).symm.trans
          ((congrArg ((endSign t).app l) (e₁ x)).symm.trans hw)
        exact ⟨x, rfl⟩
  · exact fun x y e ↦ Subtype.ext (Subtype.ext (congrArg (fun z ↦ z.1.1) e))
  · ext w
    refine ⟨?_, fun hw ↦ ?_⟩
    · rintro ⟨y, rfl⟩
      exact hsign b l y
    · change decide (w.1.1 ∈ (pairPart (Ioi 0) K).obj l) = b at hw
      have hm : w.1.1 ∈ (pairPart (endSlopes b) K).obj l := by
        cases b
        · exact (not_mem_pos_iff t w).1 (of_decide_eq_false hw)
        · exact of_decide_eq_true hw
      refine ⟨⟨⟨w.1.1, hm⟩, Subtype.ext ?_⟩, rfl⟩
      exact (pairSlotOf_eq_of_eq (J' := univ) ⟨w.1.1, hm⟩ ⟨w.1.1, w.1.2.1⟩ rfl).trans
        (congrArg Subtype.val w.2)

end TangleGeneral.Generation
