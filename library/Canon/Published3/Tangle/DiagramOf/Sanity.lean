/-
Tests of the diagrams of a tangle: `Published3.IsDiagramOfTangle` and
`Published3.IsDiagramOfUnorientedTangle`.
-/
import Canon.Published3.Tangle.DiagramOf
import Canon.Lemmas.Checks.TangleCodes
import Canon.Lemmas.Links3.TurnedCircle
import Canon.Lemmas.Tangle.CarrierReparam
import Canon.Lemmas.Tangle.ClosureAssembly
import Canon.Lemmas.Tangle.CodeChain
import Canon.Lemmas.Tangle.EndInvariants
import Canon.Lemmas.Tangle.VerticalEndsGeneric
import Canon.Tangle.EvenTangle.Sanity
import Canon.Tangle.KauffmanBracket.Sanity
import Canon.Tangle.Presents.Sanity

namespace Published3

open TangleB TangleB.PD LaurentPolynomial

variable {a b k l m n : ℕ} {P : PD a b} {o : P.Orientation} {T T' : TangleB k l}

/-! ### Diagrams of an oriented tangle -/

/-- The plane diagram of a tangle in generic position is a diagram of it. -/
theorem IsDiagramOfTangle.of_presents (h : P.Presents o T) : IsDiagramOfTangle P o T :=
  ⟨T, .refl T, h⟩

/-- Isotopic tangles have the same diagrams. -/
theorem isDiagramOfTangle_iff_of_isotopicB (h : T.IsotopicB T') :
    IsDiagramOfTangle P o T ↔ IsDiagramOfTangle P o T' :=
  ⟨fun ⟨S, hS, hP⟩ => ⟨S, hS.trans h, hP⟩, fun ⟨S, hS, hP⟩ => ⟨S, hS.trans h.symm, hP⟩⟩

/-- A diagram of a tangle has the end points of the tangle, directed in the same way: at the
bottom the sign `-` belongs to a strand that starts, at the top the sign `+`. -/
theorem IsDiagramOfTangle.words_eq (h : IsDiagramOfTangle P o T) :
    (T.botWord = List.ofFn fun i : Fin a => !o.out (Sum.inr (Sum.inl i))) ∧
      T.topWord = List.ofFn fun i : Fin b => o.out (Sum.inr (Sum.inr i)) := by
  obtain ⟨S, hS, hP⟩ := h
  exact ⟨hS.botWord_eq.symm.trans hP.botWord_eq, hS.topWord_eq.symm.trans hP.topWord_eq⟩

/-- Every `(m, n)`-tangle has a diagram. -/
theorem exists_isDiagramOfTangle (hT : T.IsEvenTangle m n) :
    ∃ (P : PD (2 * n) (2 * m)) (o : P.Orientation), IsDiagramOfTangle P o T := by
  obtain ⟨S, hS, -, -, P, o, hP⟩ := Checks.TangleCodes.exists_fixedEndIsotopic_presents hT
  exact ⟨P, o, S, hS.isotopic.symm, hP⟩

/-- A circle that is seen edge-on has no plane diagram of its own, but the diagram of a round
circle is a diagram of it. -/
theorem isDiagramOfTangle_turnedCircle :
    (∀ (P : PD 0 0) (o : P.Orientation), ¬ P.Presents o (turnedCircle (Real.pi / 2))) ∧
      IsDiagramOfTangle (Example.circles 1) (Example.circlesOrient 1)
        (turnedCircle (Real.pi / 2)) :=
  ⟨fun _ _ h => not_hasGenericProjection_turnedCircle h.1, _, isotopicB_turnedCircle 0 _,
    turnedCircle_zero ▸ (presents_circles_iff 1 _ 2 2 1 1 (1 / 2) _ _ _ _ _).2 rfl⟩

/-- A diagram of an `(m, n)`-tangle is the plane diagram of an `(m, n)`-tangle isotopic to it. -/
theorem IsDiagramOfTangle.exists_isEvenTangle {P : PD (2 * n) (2 * m)} {o : P.Orientation}
    (h : IsDiagramOfTangle P o T) (hT : T.IsEvenTangle m n) :
    ∃ S : TangleB k l, S.IsotopicB T ∧ S.IsEvenTangle m n ∧ P.Presents o S := by
  obtain ⟨S, hS, hP⟩ := h
  obtain ⟨S₁, hr, hS₁⟩ := hS.exists_rescaling
  have hP₁ : P.toRaw.Presents o.toRaw S₁ := RawPD.Presents.of_isRescaling hP hr
  obtain ⟨S₂, hj, hv⟩ := hP₁.1.exists_genericJoined_hasVerticalEnds
  have h₂ := hj.fixedEndIsotopic
  refine ⟨S₂, h₂.isotopic.symm.trans hS₁.isotopic, ⟨?_, ?_, hv⟩, hP₁.of_genericJoined hj⟩
  · rw [← h₂.height_eq, hS₁.height_eq, hT.1]
  · rw [← h₂.range_endPoint_eq, hS₁.range_endPoint_eq, hT.2.1]

/-- The diagrams of one `(m, n)`-tangle have the same normalised Kauffman bracket. -/
theorem IsDiagramOfTangle.normalizedBracket_eq {c : ℕ} {T : TangleB (n + m) c}
    {P P' : PD (2 * n) (2 * m)} {o : P.Orientation} {o' : P'.Orientation}
    (hT : T.IsEvenTangle m n) (h : IsDiagramOfTangle P o T) (h' : IsDiagramOfTangle P' o' T) :
    P.normalizedBracket o = P'.normalizedBracket o' := by
  obtain ⟨S, hS, hSe, hP⟩ := h.exists_isEvenTangle hT
  obtain ⟨S', hS', hSe', hP'⟩ := h'.exists_isEvenTangle hT
  have key := RawPD.Presents.normalizedBracket_eq_of_isotopic ((presents_toRaw P o S).2 hP)
    ((presents_toRaw P' o' S').2 hP') hSe hSe' (hS.trans hS'.symm)
  rwa [normalizedBracket_toRaw, normalizedBracket_toRaw] at key

/-- The diagram of a Hopf link with two crossings is a diagram of the link of a tilted and a flat
circle, and the diagram of two separate circles is not. -/
theorem isDiagramOfTangle_tiltedHopf :
    IsDiagramOfTangle Example.hopf Example.hopfUp tiltedHopf ∧
      ¬ IsDiagramOfTangle (Example.circles 2) (Example.circlesOrient 2) tiltedHopf := by
  refine ⟨.of_presents presents_hopf, fun h => ?_⟩
  have hg : IsIncrDiffeo fun x : ℝ => 1 / 2 * x :=
    ⟨contDiff_const.mul contDiff_id, fun t => by simp, fun y => ⟨2 * y, by ring⟩⟩
  have hf : IsIncrDiffeo fun x : ℝ => x := ⟨contDiff_id, fun t => by simp, fun y => ⟨y, rfl⟩⟩
  -- the link in a box of height `1`
  let S : TangleB (0 + 0) 2 := tiltedHopf.rescale _ _ hf hg rfl (mul_zero _)
  have hS : tiltedHopf.IsotopicB S :=
    IsRescaling.isotopic ⟨_, _, isRescalingVia_rescale tiltedHopf hf hg rfl (mul_zero _)⟩
  have hSe : S.IsEvenTangle 0 0 :=
    (isEvenTangle_iff_of_no_arcs S 0 0).2 ⟨show (1 / 2 * 2 : ℝ) = 1 by norm_num, rfl, rfl⟩
  have key := IsDiagramOfTangle.normalizedBracket_eq (m := 0) (n := 0) hSe
    ((isDiagramOfTangle_iff_of_isotopicB hS).1 (.of_presents presents_hopf))
    ((isDiagramOfTangle_iff_of_isotopicB hS).1 h)
  have hT : ∀ i j : ℤ, (T i : LaurentPolynomial ℤ).coeff j = if i = j then 1 else 0 :=
    fun i j => by rw [LaurentPolynomial.T, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  have h1 := DFunLike.congr_fun key empty00
  have hx : (Example.circles 2).xCount (Example.circlesOrient 2) = 0 :=
    Finset.card_eq_zero.2 (Finset.eq_empty_of_forall_notMem fun c => c.elim0)
  have hy : (Example.circles 2).yCount (Example.circlesOrient 2) = 0 :=
    Finset.card_eq_zero.2 (Finset.eq_empty_of_forall_notMem fun c => c.elim0)
  have hp : (T 1 + T (-1) : LaurentPolynomial ℤ) ^ 2 = T 2 + T 0 + (T 0 + T (-2)) := by
    rw [pow_two, add_mul, mul_add, mul_add, ← T_add, ← T_add, ← T_add, ← T_add]
    norm_num
  have hz : 2 * ((0 : ℕ) : ℤ) - ((0 : ℕ) : ℤ) = 0 := by norm_num
  rw [normalizedBracket_hopf, normalizedBracket_apply, hx, hy, bracket_circles, hp, hz, pow_zero,
    one_mul, T_zero, one_mul, ← T_zero] at h1
  have h2 := congrArg (fun p : LaurentPolynomial ℤ => p.coeff (-6)) h1
  simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hT] at h2
  norm_num at h2

/-! ### Diagrams of an unoriented tangle -/

/-- A diagram of an oriented tangle is a diagram of the unoriented tangle. -/
theorem IsDiagramOfTangle.unoriented (h : IsDiagramOfTangle P o T) :
    IsDiagramOfUnorientedTangle P T :=
  ⟨T, o, rfl, rfl, rfl, h⟩

/-- The diagram of a round circle is a diagram of the unoriented circle that is seen edge-on. -/
theorem isDiagramOfUnorientedTangle_turnedCircle :
    IsDiagramOfUnorientedTangle (Example.circles 1) (turnedCircle (Real.pi / 2)) :=
  isDiagramOfTangle_turnedCircle.2.unoriented

/-- The diagrams of an unoriented tangle depend on the image of the tangle only. -/
theorem isDiagramOfUnorientedTangle_iff_of_carrier_eq (hw : T.width = T'.width)
    (hh : T.height = T'.height) (hc : T.carrier = T'.carrier) :
    IsDiagramOfUnorientedTangle P T ↔ IsDiagramOfUnorientedTangle P T' := by
  unfold IsDiagramOfUnorientedTangle
  rw [hw, hh, hc]

/-- A code is a diagram of an unoriented tangle exactly when, with some orientation, it is a
diagram of the tangle with some of its components run backwards. -/
theorem isDiagramOfUnorientedTangle_iff_reverse :
    IsDiagramOfUnorientedTangle P T ↔
      ∃ (o : P.Orientation) (s : Fin k → Bool) (r : Fin l → Bool),
        IsDiagramOfTangle P o (T.reverse s r) := by
  constructor
  · rintro ⟨S, o, hw, hh, hc, h⟩
    obtain ⟨s, r, hr⟩ := exists_isReparam_reverse_of_carrier_eq hw.symm hh.symm hc.symm
    exact ⟨o, s, r, (isDiagramOfTangle_iff_of_isotopicB hr.fixedEndIsotopic.isotopic).2 h⟩
  · rintro ⟨o, s, r, h⟩
    exact ⟨T.reverse s r, o, rfl, rfl, T.carrier_reverse s r, h⟩

/-- Isotopic tangles have the same unoriented diagrams. -/
theorem isDiagramOfUnorientedTangle_iff_of_isotopicB (h : T.IsotopicB T') :
    IsDiagramOfUnorientedTangle P T ↔ IsDiagramOfUnorientedTangle P T' := by
  suffices key : ∀ {S S' : TangleB k l}, S.IsotopicB S' → IsDiagramOfUnorientedTangle P S →
      IsDiagramOfUnorientedTangle P S' from ⟨key h, key h.symm⟩
  intro S S' hS hP
  obtain ⟨o, s, r, hP⟩ := isDiagramOfUnorientedTangle_iff_reverse.1 hP
  obtain ⟨S₁, ⟨f, g, hr⟩, hS₁⟩ := hS.exists_rescaling
  obtain ⟨s', r', h'⟩ := hS₁.exists_reverse s r
  have hr' : (S.reverse s r).IsRescaling (S₁.reverse s r) :=
    ⟨f, g, .of_forall hr.diffeo_fst hr.diffeo_snd hr.fst_zero hr.fst_width hr.snd_zero
      hr.snd_height (fun i t => hr.arc_eq i _) (fun j t => hr.circle_eq j _)⟩
  exact isDiagramOfUnorientedTangle_iff_reverse.2 ⟨o, s', r',
    (isDiagramOfTangle_iff_of_isotopicB (hr'.isotopic.trans h'.isotopic)).1 hP⟩

/-- A diagram of an unoriented tangle has as many end points on both faces as the tangle. -/
theorem length_words_of_isDiagramOfUnorientedTangle (h : IsDiagramOfUnorientedTangle P T) :
    T.botWord.length = a ∧ T.topWord.length = b := by
  obtain ⟨S, o, hw, hh, hc, h⟩ := h
  have hr : Set.range S.endPoint = Set.range T.endPoint := range_endPoint_congr hh hc
  have key : ∀ (U : TangleB k l) (z : ℝ), Nat.card {e : Fin k × Bool // (U.endPoint e).2.2 = z} =
      Nat.card {p : Set.range U.endPoint // p.1.2.2 = z} := fun U z =>
    Nat.card_congr ((Equiv.ofInjective _ U.endPoint_injective).subtypeEquiv fun _ => Iff.rfl)
  have h0 := card_ends_eq_length_words S
  have h1 := card_ends_eq_length_words T
  rw [key, key, hr, hh] at h0
  rw [key, key] at h1
  rw [← h1.1, ← h1.2, h0.1, h0.2, h.words_eq.1, h.words_eq.2, List.length_ofFn, List.length_ofFn]
  exact ⟨rfl, rfl⟩

/-- The code of one strand is a diagram of the unoriented strand, whichever way the strand is
directed; with the other direction it is no diagram of the oriented strand. -/
theorem isDiagramOfUnorientedTangle_strand (s : Bool) :
    IsDiagramOfUnorientedTangle (Example.strands 1) (TangleB.strands [s]) ∧
      IsDiagramOfTangle (Example.strands 1) (Example.strandsOrient [s]) (TangleB.strands [s]) ∧
      ¬ IsDiagramOfTangle (Example.strands 1) (Example.strandsOrient [!s]) (TangleB.strands [s]) := by
  have h : IsDiagramOfTangle (Example.strands 1) (Example.strandsOrient [s]) (TangleB.strands [s]) :=
    .of_presents (presents_strands [s])
  refine ⟨h.unoriented, h, fun h' => ?_⟩
  have h1 := h.words_eq.1.symm.trans h'.words_eq.1
  have h2 := congrFun (List.ofFn_injective h1) 0
  cases s <;> simp [Example.strandsOrient] at h2

end Published3
