import Canon.Topology.Knot.Polynomial.Existence.LocalErase
import Canon.Topology.Knot.Polynomial.Existence.TangencyNoClasp

/-!
# How a curl or a tangency move changes the code

After a curl move the code has one more crossing, and an edge joins two neighbouring legs of it:
a kink, whose sign can be read off from the parity of these legs. After a tangency move the code
has two more crossings, of opposite signs, and two edges between them that bound a bigon; the leg
parities are those that the opposite signs force. Erasing the new crossings gives back the code
before the move, which is `nonempty_oIso_erase_of_isotopicIn` in both cases.

To find the kink, we use that the first diagram has no crossing in the disc. Its only arc there is
therefore carried to a time interval of the second diagram that contains the two passes of the new
crossing and no further pass. To find the bigon, we take from the tangency lemma the two arcs of
the second diagram, the fact that one of them is over at both crossings, and the opposite signs.
-/

open Set

namespace Khovanov.PlaneDiagram

open Code LinkCode

variable {E E' : PlaneDiagram}
variable {R : Set (ℝ × ℝ)}

/-- If one pass succeeds another, the outgoing leg of the earlier and the incoming leg of the
later are the two ends of an edge. -/
lemma edge_of_succ {v w : E.crossings} {k l : ZMod 4} {P Q : Pass E}
    (out : leg v k = (P, true)) (inc : leg w l = (Q, false))
    (next : succ E P = Q) :
    (code E).α (v, k) = (w, l) ∧ (code E).α (w, l) = (v, k) := by
  have there : (code E).α (v, k) = (w, l) := by
    apply (legEquiv E).injective
    refine (legEquiv_α _).trans ?_
    change germα (leg v k) = leg w l
    rw [out, inc]
    simp [germα, next]
  exact ⟨there, there ▸ (code E).α_α _⟩

/-- Whatever times are chosen for the two branches at a crossing, the points reached are those of
its over pass and its under pass. -/
lemma IsCrossing.eq_pt {x : E.crossings} {m n : Fin E.n} {t u : ℝ}
    (meets : E.IsCrossing x m t n u) :
    E.toFun m t = (overPass x).pt ∧ E.toFun n u = (underPass x).pt := by
  obtain ⟨_, _, top, bottom⟩ := isCrossing_iff.1 meets
  constructor
  · rw [← top, Pass.pt_mk']
  · rw [← bottom, Pass.pt_mk']

/-- Let two different passes lie in a time interval of length less than one turn, and suppose that
the component meets no double point inside the interval except at these passes. Then one of the
two is the successor of the other. -/
lemma succ_eq_or_succ_eq_of_interval {P Q : Pass E} (distinct : P ≠ Q)
    {m : Fin E.n} {lo hi t u : ℝ} (short : hi < lo + 1)
    (ht : t ∈ Icc lo hi) (hu : u ∈ Icc lo hi)
    (atP : E.toFun m t = P.pt) (atQ : E.toFun m u = Q.pt)
    (others : ∀ r ∈ Ioo lo hi, (E.toFun m r).1 ∈ E.crossings →
      E.toFun m r = P.pt ∨ E.toFun m r = Q.pt) :
    succ E P = Q ∨ succ E Q = P := by
  have free : ∀ r ∈ Ioo lo hi, r ≠ t → r ≠ u → (E.toFun m r).1 ∉ E.crossings := by
    intro r hr hrt hru hrc
    have hr' : r ∈ Icc lo hi := Ioo_subset_Icc_self hr
    rcases others r hr hrc with e | e
    · exact hrt (TangencyArcs.eq_of_toFun_eq short hr' ht (e.trans atP.symm))
    · exact hru (TangencyArcs.eq_of_toFun_eq short hr' hu (e.trans atQ.symm))
  have htu : t ≠ u := by
    rintro rfl
    exact distinct (Pass.eq_of_pt_eq (atP.symm.trans atQ))
  rcases lt_or_gt_of_ne htu with before | after
  · left
    refine succ_eq_of_no_crossing atP atQ before (by linarith [ht.1, hu.2]) fun r hr => ?_
    exact free r ⟨ht.1.trans_lt hr.1, hr.2.trans_le hu.2⟩ hr.1.ne' hr.2.ne
  · right
    refine succ_eq_of_no_crossing atQ atP after (by linarith [hu.1, ht.2]) fun r hr => ?_
    exact free r ⟨hu.1.trans_lt hr.1, hr.2.trans_le ht.2⟩ hr.2.ne hr.1.ne'

/-! ### Curl moves -/

/-- One of the two passes of the crossing made by a curl move is the successor of the other. -/
lemma IsCurlMove.succ_eq_or_succ_eq {δ : SignType} (move : E.IsCurlMove δ R E')
    {v : E'.crossings} (vIn : v.1 ∈ R) :
    succ E' (overPass v) = underPass v ∨
      succ E' (underPass v) = overPass v := by
  obtain ⟨-, isotopic, free, -, -, -, z, only, -, c, lo, hi, arc, lohi, inj, inner, -⟩ := move
  obtain ⟨agr⟩ := isotopic.nonempty_agreement
  have short : agr.φ c hi < agr.φ c lo + 1 := by
    rw [← agr.shift]
    exact agr.mono c (TangencyArcs.lt_add_one_of_injOn lohi.le inj)
  -- the arc of `E` is carried to an interval containing every pass of the crossing
  have reached : ∀ P : Pass E', P.cross = v →
      ∃ t ∈ Icc (agr.φ c lo) (agr.φ c hi), E'.toFun (agr.σ c) t = P.pt := by
    intro P hP
    have PIn : P.pt.1 ∈ R := by
      rw [← Pass.cross_val, hP]
      exact vIn
    obtain ⟨n, t, hn, ht⟩ := agr.exists_eq P.comp P.t
    have ptEq : P.pt = E'.toFun (agr.σ n) (agr.φ n t) := by
      rw [hn, ht]
      rfl
    rw [ptEq] at PIn ⊢
    have tIn := (agr.mem_iff n t).1 PIn
    obtain ⟨r, hr, hrt⟩ := arc.subset ⟨TangencyArcs.mem_image n t, tIn⟩
    refine ⟨agr.φ c r, ⟨(agr.mono c).monotone hr.1, (agr.mono c).monotone hr.2⟩, ?_⟩
    refine (agr.toFun_eq_iff _ _ _ _).2 ?_
    by_contra differ
    exact (eq_empty_iff_forall_notMem.1 free) _ ⟨⟨c, n, r, t, hrt, rfl, differ⟩, tIn⟩
  obtain ⟨t, ht, atOver⟩ := reached _ (cross_overPass v)
  obtain ⟨u, hu, atUnder⟩ := reached _ (cross_underPass v)
  refine succ_eq_or_succ_eq_of_interval (partner_ne (overPass v)).symm short ht hu
    atOver atUnder ?_
  -- no other crossing is met inside that interval
  intro r hr hrc
  obtain ⟨q, rfl⟩ := (agr.φ c).surjective r
  have hq : q ∈ Ioo lo hi := ⟨(agr.mono c).lt_iff_lt.1 hr.1, (agr.mono c).lt_iff_lt.1 hr.2⟩
  have qIn : (E'.toFun (agr.σ c) (agr.φ c q)).1 ∈ R :=
    interior_subset ((agr.inside c q).2 (inner q hq))
  have same : (Pass.mk' (agr.σ c) (agr.φ c q) hrc).cross = (overPass v).cross := by
    rw [cross_overPass, Subtype.ext_iff,
      Pass.cross_val, Pass.pt_mk']
    exact (only.subset ⟨hrc, qIn⟩).trans (only.subset ⟨v.2, vIn⟩).symm
  rcases eq_or_ne (Pass.mk' (agr.σ c) (agr.φ c q) hrc) (overPass v) with top | top
  · left
    rw [← top, Pass.pt_mk']
  · right
    rw [underPass, ← eq_partner_of_cross_eq same top, Pass.pt_mk']

/-- If one pass of a crossing is the successor of the other, an edge joins two neighbouring legs
of the crossing. The first of these legs is even for a positive crossing and odd for a negative
one. -/
lemma exists_kink {v : E.crossings}
    (adj : succ E (overPass v) = underPass v ∨ succ E (underPass v) = overPass v) :
    ∃ i : ZMod 4, (code E).α (v, i) = (v, i + 1) ∧ (ε v = 1 ↔ Even i.val) := by
  rcases Int.units_eq_one_or (ε v) with sg | sg <;> rcases adj with next | next
  · refine ⟨0, ?_, iff_of_true sg (by decide)⟩
    exact (edge_of_succ (k := 1) (l := 0) (by simp [sg]) (by simp) next).2
  · refine ⟨2, ?_, iff_of_true sg (by decide)⟩
    exact (edge_of_succ (k := 2) (l := 3) (by simp) (by simp [sg]) next).1
  · refine ⟨3, ?_, iff_of_false (by rw [sg]; decide) (by decide)⟩
    exact (edge_of_succ (k := 3) (l := 0) (by simp [sg]) (by simp) next).1
  · refine ⟨1, ?_, iff_of_false (by rw [sg]; decide) (by decide)⟩
    exact (edge_of_succ (k := 2) (l := 1) (by simp) (by simp [sg]) next).2

/-- Erasing from the code after a curl move a kink, whose sign is that of the curl, gives the code
before the move. -/
theorem code_curl {δ : SignType} (move : E.IsCurlMove δ R E') :
    ∃ (v : (code E').C) (i : ZMod 4),
      (code E').α (v, i) = (v, i + 1) ∧ (δ = 1 ↔ Even i.val) ∧
        Nonempty (OIso (orient E) ((orient E').erase {v})) := by
  have adj : ∀ w : E'.crossings, w.1 ∈ R →
      succ E' (overPass w) = underPass w ∨ succ E' (underPass w) = overPass w :=
    fun w wIn => move.succ_eq_or_succ_eq wIn
  obtain ⟨disc, isotopic, free, -, -, -, z, only, signed, -⟩ := move
  have zIn : z ∈ E'.crossings ∩ R := only.superset rfl
  obtain ⟨i, edge, parity⟩ := exists_kink (adj ⟨z, zIn.1⟩ zIn.2)
  refine ⟨⟨z, zIn.1⟩, i, edge, ?_, nonempty_oIso_erase_of_isotopicIn isotopic
    (TangencyArcs.isClosed_of_disc disc) (fun w hw wIn => free.subset ⟨hw, wIn⟩) _
    fun w => ?_⟩
  · rw [← parity, PlaneDiagram.ε, ← (hasSign_iff_sgn ⟨z, zIn.1⟩ δ).1 signed]
    change sgn (⟨z, zIn.1⟩ : E'.crossings) = 1 ↔
      (if sgn (⟨z, zIn.1⟩ : E'.crossings) = 1 then (1 : ℤˣ) else -1) = 1
    split_ifs with pos <;> simp [pos]
  · refine Finset.mem_singleton.trans
      ⟨fun e => ?_, fun wIn => Subtype.ext (only.subset ⟨w.2, wIn⟩)⟩
    have wz : w.1 = z := congrArg Subtype.val e
    exact wz ▸ zIn.2

/-! ### Tangency moves -/

/-- The two crossings made by a tangency move have opposite signs. Their under passes are
consecutive, and their over passes are consecutive too, in one of the two orders. -/
lemma IsTangencyMove.exists_lens (move : E.IsTangencyMove R E') :
    ∃ v w : E'.crossings, v ≠ w ∧
      E'.crossings ∩ R = {v.1, w.1} ∧ ε w = -ε v ∧
      succ E' (underPass v) = underPass w ∧
      (succ E' (overPass v) = overPass w ∨
        succ E' (overPass w) = overPass v) := by
  obtain ⟨γ, lo, hi, arcs, union, apart, cover, carry⟩ := TangencyArcs.exists_arcs move
  obtain ⟨m, n, hnm, tops⟩ :=
    TangencyArcs.sameOver move γ lo hi arcs union apart cover carry
  obtain ⟨v, w, hvw, both⟩ := Set.ncard_eq_two.1 move.2.2.2.2.2.1
  have vIn : v ∈ E'.crossings ∩ R := both.superset (mem_insert _ _)
  have wIn : w ∈ E'.crossings ∩ R := both.superset (mem_insert_of_mem _ rfl)
  have distinct : (⟨v, vIn.1⟩ : E'.crossings) ≠ ⟨w, wIn.1⟩ :=
    fun e => hvw (congrArg Subtype.val e)
  obtain ⟨s, hs, t, ht, crossV⟩ := tops v vIn
  obtain ⟨s', hs', t', ht', crossW⟩ := tops w wIn
  have simple : ∀ r, InjOn (fun τ => (E'.toFun (γ r) τ).1) (Icc (lo r) (hi r)) := by
    intro r
    have between := TangencyArcs.crossings_between move arcs union apart carry
    exact TangencyArcs.injOn_of_noSelf (arcs r).2.1
      (TangencyArcs.noSelf_of_between union apart between r)
  -- an arc through both crossings meets them consecutively
  have consecutive : ∀ (r : Fin 2) (x y : ℝ) (P Q : Pass E'),
      x ∈ Icc (lo r) (hi r) → y ∈ Icc (lo r) (hi r) →
      E'.toFun (γ r) x = P.pt → E'.toFun (γ r) y = Q.pt →
      (E'.toFun (γ r) x).1 = v → (E'.toFun (γ r) y).1 = w →
      succ E' P = Q ∨ succ E' Q = P := by
    intro r x y P Q hx hy atP atQ xv yw
    have hPQ : P ≠ Q := fun e => hvw (by rw [← xv, ← yw, atP, atQ, e])
    refine succ_eq_or_succ_eq_of_interval hPQ (arcs r).2.1 hx hy atP atQ fun τ hτ hτc => ?_
    have τIn := interior_subset ((arcs r).2.2.2.2 τ hτ)
    rcases both.subset ⟨hτc, τIn⟩ with e | e
    · have τx : τ = x := simple r (Ioo_subset_Icc_self hτ) hx (e.trans xv.symm)
      exact Or.inl (by rw [τx, atP])
    · have τy : τ = y := simple r (Ioo_subset_Icc_self hτ) hy (e.trans yw.symm)
      exact Or.inr (by rw [τy, atQ])
  have ptV := IsCrossing.eq_pt (x := ⟨v, vIn.1⟩) crossV
  have ptW := IsCrossing.eq_pt (x := ⟨w, wIn.1⟩) crossW
  have overs := consecutive m s s' _ _ hs hs' ptV.1 ptW.1 crossV.1 crossW.1
  have unders := consecutive n t t' _ _ ht ht' ptV.2 ptW.2 crossV.2.1 crossW.2.1
  -- the tangency lemma makes the signs opposite
  have signV := (hasSign_iff_sgn ⟨v, vIn.1⟩ _).1 ⟨_, _, _, _, crossV, rfl⟩
  have signW := (hasSign_iff_sgn ⟨w, wIn.1⟩ _).1 ⟨_, _, _, _, crossW, rfl⟩
  have opposite : sgn (⟨w, wIn.1⟩ : E'.crossings) = -sgn (⟨v, vIn.1⟩ : E'.crossings) := by
    rw [signV, signW, eq_comm, neg_eq_iff_eq_neg]
    obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ :=
      (by decide : ∀ i j : Fin 2, j ≠ i → i = 0 ∧ j = 1 ∨ i = 1 ∧ j = 0) m n hnm
    · have key := (TangencyArcs.sameOver_iff_sign_opposite move arcs union apart carry hs ht
        (crossV.1.trans crossV.2.1.symm) hs' ht' (crossW.1.trans crossW.2.1.symm)
        fun e => hvw (by rw [← crossV.1, (Prod.mk.inj e).1, crossW.1])).1
          (iff_of_true crossV.2.2 crossW.2.2)
      rwa [if_pos crossV.2.2, if_pos crossW.2.2] at key
    · have key := (TangencyArcs.sameOver_iff_sign_opposite move arcs union apart carry ht hs
        (crossV.2.1.trans crossV.1.symm) ht' hs' (crossW.2.1.trans crossW.1.symm)
        fun e => hvw (by rw [← crossV.2.1, (Prod.mk.inj e).1, crossW.2.1])).1
          (iff_of_false crossV.2.2.not_gt crossW.2.2.not_gt)
      rwa [if_neg crossV.2.2.not_gt, if_neg crossW.2.2.not_gt] at key
  have unitSigns : ε (⟨w, wIn.1⟩ : E'.crossings) = -ε (⟨v, vIn.1⟩ : E'.crossings) := by
    refine Units.ext ?_
    rw [Units.val_neg, ε_coe, ε_coe, opposite]
    cases sgn (⟨v, vIn.1⟩ : E'.crossings) <;> rfl
  -- name first the crossing whose under pass comes first
  rcases unders with first | first
  · exact ⟨_, _, distinct, both, unitSigns, first, overs⟩
  · exact ⟨_, _, distinct.symm, both.trans (pair_comm _ _), by rw [unitSigns, neg_neg], first,
      overs.symm⟩

/-- Let two crossings have opposite signs, with consecutive under passes and consecutive over
passes. Then two edges join them, at legs whose parities are those of a bigon. -/
lemma exists_bigon {v w : E.crossings}
    (unders : succ E (underPass v) = underPass w)
    (overs : succ E (overPass v) = overPass w ∨ succ E (overPass w) = overPass v)
    (signs : ε w = -ε v) :
    ∃ i j : ZMod 4, (code E).α (v, i) = (w, j) ∧
      (code E).α (v, i + 1) = (w, j - 1) ∧ Even (i - j) := by
  have low : (code E).α (v, 2) = (w, 0) := (edge_of_succ (by simp) (by simp) unders).1
  have high : (code E).α (v, 1) = (w, 1) ∨ (code E).α (v, 3) = (w, 3) := by
    rcases overs with next | next <;> rcases Int.units_eq_one_or (ε v) with sg | sg <;>
      rw [sg] at signs
    · left
      exact (edge_of_succ (by simp [sg]) (by simp [signs]) next).1
    · right
      exact (edge_of_succ (by simp [sg]) (by simp [signs]) next).1
    · right
      exact (edge_of_succ (by simp [signs]) (by simp [sg]) next).2
    · left
      exact (edge_of_succ (by simp [signs]) (by simp [sg]) next).2
  rcases high with edge | edge
  · exact ⟨1, 1, edge, low, ⟨0, rfl⟩⟩
  · exact ⟨2, 0, low, edge, ⟨1, rfl⟩⟩

/-- Erasing a bigon from the code after a tangency move gives the code before the move. -/
theorem code_tangency (move : E.IsTangencyMove R E') :
    ∃ (v w : (code E').C) (i j : ZMod 4), v ≠ w ∧
      (code E').α (v, i) = (w, j) ∧ (code E').α (v, i + 1) = (w, j - 1) ∧
      Even (i - j) ∧ Nonempty (OIso (orient E) ((orient E').erase {v, w})) := by
  obtain ⟨v, w, hvw, both, signs, unders, overs⟩ := move.exists_lens
  obtain ⟨i, j, edge, edge', even⟩ := exists_bigon unders overs signs
  obtain ⟨disc, isotopic, free, -⟩ := move
  refine ⟨v, w, i, j, hvw, edge, edge', even, nonempty_oIso_erase_of_isotopicIn isotopic
    (TangencyArcs.isClosed_of_disc disc) (fun z hz zIn => free.subset ⟨hz, zIn⟩) _
    fun z => ?_⟩
  refine ((Finset.mem_insert (α := (code E').C)).trans
    (or_congr_right Finset.mem_singleton)).trans
      ⟨?_, fun zIn => (both.subset ⟨z.2, zIn⟩).imp Subtype.ext Subtype.ext⟩
  rintro (rfl | rfl)
  · exact (both.superset (mem_insert _ _)).2
  · exact (both.superset (mem_insert_of_mem _ rfl)).2

end Khovanov.PlaneDiagram
