import Canon.Skein.TQFT.ColouringBasisVector

namespace ColouringBasisVectorSanity

open Skein Skein.SikoraGraph

/-- At a vertex of valence one an admissible labelling puts `0` on the edge: the padded triple
`(a, 0, 0)` meets the triangle inequality `a ≤ 0 + 0` only at `a = 0`.
See more: Freedman, Walker and Wang, Quantum SU(2) faithfully detects mapping class groups modulo
center, §2, Fact 2.4, pdf p. 6.
Catalogue: qt-con-colouring-basis-vector. -/
theorem univalent_label_eq_zero {S : SikoraGraph} {r : ℕ} {w : S.E ⊕ S.L → ℕ}
    (hw : S.IsAdmissibleLabelling r w) {v : S.V}
    (hval : Set.ncard {h : S.E × Bool | S.vertexOf h = v} = 1) (h : S.E × Bool)
    (hv : S.vertexOf h = v) : w (.inl h.1) = 0 := by
  have hmaps := (S.incidenceIndex_bijOn v).mapsTo hv
  have hcard : Set.ncard {h : S.E × Bool | (bif h.2 then S.tgt h.1 else S.src h.1) = v} = 1 :=
    hval
  rw [hcard, Set.mem_Icc] at hmaps
  have hi : S.incidenceIndex h = 1 := by omega
  have h1 := incidenceLabel_eq w h hv hi
  have h2 : S.incidenceLabel w v 2 = 0 := incidenceLabel_eq_zero_of_lt w (by omega)
  have h3 : S.incidenceLabel w v 3 = 0 := incidenceLabel_eq_zero_of_lt w (by omega)
  have ht := (hw.2 v).2.2.2.2.1
  rw [h1, h2, h3] at ht
  omega

/-- At a vertex of valence two an admissible labelling puts equal labels on the two edge ends:
the padded triple `(a, b, 0)` meets `a ≤ b + 0` and `b ≤ 0 + a` only at `a = b`.
See more: Freedman, Walker and Wang, Quantum SU(2) faithfully detects mapping class groups modulo
center, §2, Fact 2.4, pdf p. 6.
Catalogue: qt-con-colouring-basis-vector. -/
theorem bivalent_labels_eq {S : SikoraGraph} {r : ℕ} {w : S.E ⊕ S.L → ℕ}
    (hw : S.IsAdmissibleLabelling r w) {v : S.V}
    (hval : Set.ncard {h : S.E × Bool | S.vertexOf h = v} = 2) (h h' : S.E × Bool)
    (hv : S.vertexOf h = v) (hv' : S.vertexOf h' = v) (hne : h ≠ h') :
    w (.inl h.1) = w (.inl h'.1) := by
  have hb := S.incidenceIndex_bijOn v
  have hcard : Set.ncard {h : S.E × Bool | (bif h.2 then S.tgt h.1 else S.src h.1) = v} = 2 :=
    hval
  have hm := hb.mapsTo hv
  have hm' := hb.mapsTo hv'
  rw [hcard, Set.mem_Icc] at hm hm'
  have hdiff : S.incidenceIndex h ≠ S.incidenceIndex h' := fun he => hne (hb.injOn hv hv' he)
  have h3 : S.incidenceLabel w v 3 = 0 := incidenceLabel_eq_zero_of_lt w (by omega)
  have ht := hw.2 v
  obtain ⟨-, -, -, hk, hi, hj, -, -⟩ := ht
  rw [h3] at hk hi hj
  have e1 := incidenceLabel_eq w h hv rfl
  have e2 := incidenceLabel_eq w h' hv' rfl
  rcases (show S.incidenceIndex h = 1 ∨ S.incidenceIndex h = 2 by omega) with h1 | h1 <;>
    rcases (show S.incidenceIndex h' = 1 ∨ S.incidenceIndex h' = 2 by omega) with h2 | h2
  · exact absurd (h1.trans h2.symm) hdiff
  · rw [h1] at e1
    rw [h2] at e2
    omega
  · rw [h1] at e1
    rw [h2] at e2
    omega
  · exact absurd (h1.trans h2.symm) hdiff

/-- On the core circle (one free loop, no vertex) a labelling is admissible exactly when its
label lies in `0, …, r − 2`: the labellings of Fact 2.6 in genus one are the colours of the core.
See more: Freedman, Walker and Wang, Quantum SU(2) faithfully detects mapping class groups modulo
center, §2, Fact 2.6, pdf p. 9.
Catalogue: qt-con-colouring-basis-vector. -/
theorem circle_isAdmissibleLabelling_iff (r : ℕ) (w : SikoraGraph.circle.E ⊕ Unit → ℕ) :
    SikoraGraph.circle.IsAdmissibleLabelling r w ↔ w (.inr ()) < r - 1 := by
  constructor
  · intro hw
    exact Finset.mem_range.1 (hw.1 (.inr ()))
  · intro hw
    refine ⟨?_, fun v => v.elim⟩
    rintro (e | ⟨⟩)
    · exact e.elim
    · exact Finset.mem_range.2 hw

/-- The core circle has exactly `r − 1` admissible labellings at level `r`.
See more: Freedman, Walker and Wang, Quantum SU(2) faithfully detects mapping class groups modulo
center, §2, Fact 2.6, pdf p. 9.
Catalogue: qt-con-colouring-basis-vector. -/
theorem card_circle_admissibleLabelling (r : ℕ) :
    Nat.card (SikoraGraph.circle.AdmissibleLabelling r) = r - 1 := by
  let f : SikoraGraph.circle.AdmissibleLabelling r ≃ Fin (r - 1) :=
    { toFun := fun w => ⟨w.1 (.inr ()), (circle_isAdmissibleLabelling_iff r w.1).1 w.2⟩
      invFun := fun n => ⟨fun _ => n.1, (circle_isAdmissibleLabelling_iff r _).2 n.2⟩
      left_inv := by
        rintro ⟨w, hw⟩
        apply Subtype.ext
        funext x
        rcases x with e | ⟨⟩
        · exact e.elim
        · rfl
      right_inv := fun n => rfl }
  rw [Nat.card_congr f, Nat.card_eq_fintype_card, Fintype.card_fin]

/-- The theta graph: two vertices `false`, `true` and three edges from `false` to `true`; the end
of edge `e` at either vertex is numbered `e + 1`. It is a spine of the genus-two handlebody.
See more: Freedman, Walker and Wang, Quantum SU(2) faithfully detects mapping class groups modulo
center, §2, Fact 2.6, pdf p. 9.
Catalogue: qt-con-colouring-basis-vector. -/
def theta : SikoraGraph where
  V := Bool
  E := Fin 3
  L := Empty
  src _ := false
  tgt _ := true
  incidenceIndex h := h.1.val + 1
  incidenceIndex_bijOn v := by
    have hs : {h : Fin 3 × Bool | (bif h.2 then true else false) = v} =
        Set.range fun e : Fin 3 => (e, v) := by
      ext ⟨e, b⟩
      cases b <;> cases v <;> simp
    rw [hs, Set.ncard_range_of_injective (fun e e' h => (Prod.mk.inj h).1),
      Nat.card_eq_fintype_card, Fintype.card_fin]
    refine ⟨?_, ?_, ?_⟩
    · rintro _ ⟨e, rfl⟩
      simp only [Set.mem_Icc]
      omega
    · rintro _ ⟨e, rfl⟩ _ ⟨e', rfl⟩ h
      simp only [Prod.mk.injEq, and_true]
      exact Fin.ext (by simpa using h)
    · intro n hn
      simp only [Set.mem_Icc] at hn
      exact ⟨(⟨n - 1, by omega⟩, v), ⟨_, rfl⟩, by simp only; omega⟩

/-- On the theta graph the label at the end numbered `i + 1` of either vertex is the label of
edge `i`.
See more: Freedman, Walker and Wang, Quantum SU(2) faithfully detects mapping class groups modulo
center, §2, Fact 2.4, pdf p. 6.
Catalogue: qt-con-colouring-basis-vector. -/
theorem theta_incidenceLabel (w : theta.E ⊕ theta.L → ℕ) (b : theta.V) (i : Fin 3) :
    theta.incidenceLabel w b (i.val + 1) = w (.inl i) := by
  have hv : theta.vertexOf (i, b) = b := by
    cases b <;> rfl
  exact incidenceLabel_eq w (i, b) hv rfl

/-- The end numbered `4` at a vertex of the theta graph is no end: the label read there is `0`.
See more: Freedman, Walker and Wang, Quantum SU(2) faithfully detects mapping class groups modulo
center, §2, Fact 2.4, pdf p. 6.
Catalogue: qt-con-colouring-basis-vector. -/
theorem theta_incidenceLabel_four (w : theta.E ⊕ theta.L → ℕ) (b : theta.V) :
    theta.incidenceLabel w b 4 = 0 := by
  rw [incidenceLabel, dif_neg]
  rintro ⟨⟨e, c⟩, -, he⟩
  have : e.val + 1 = 4 := he
  omega

/-- On the theta graph a labelling is admissible at level `r` exactly when its three edge labels
form an admissible triple (both vertices see the same triple).
See more: Freedman, Walker and Wang, Quantum SU(2) faithfully detects mapping class groups modulo
center, §2, Fact 2.6, pdf p. 9.
Catalogue: qt-con-colouring-basis-vector. -/
theorem theta_isAdmissibleLabelling_iff (r : ℕ) (w : theta.E ⊕ theta.L → ℕ) :
    theta.IsAdmissibleLabelling r w ↔
      QuantumGroup.IsAdmissibleColorTriple r (w (.inl (0 : Fin 3))) (w (.inl (1 : Fin 3)))
        (w (.inl (2 : Fin 3))) := by
  have key : ∀ b : theta.V,
      QuantumGroup.IsAdmissibleColorTriple r (theta.incidenceLabel w b 1)
        (theta.incidenceLabel w b 2) (theta.incidenceLabel w b 3) ↔
      QuantumGroup.IsAdmissibleColorTriple r (w (.inl (0 : Fin 3))) (w (.inl (1 : Fin 3)))
        (w (.inl (2 : Fin 3))) := by
    intro b
    have e0 : theta.incidenceLabel w b 1 = w (.inl (0 : Fin 3)) := theta_incidenceLabel w b 0
    have e1 : theta.incidenceLabel w b 2 = w (.inl (1 : Fin 3)) := theta_incidenceLabel w b 1
    have e2 : theta.incidenceLabel w b 3 = w (.inl (2 : Fin 3)) := theta_incidenceLabel w b 2
    rw [e0, e1, e2]
  constructor
  · intro hw
    exact (key false).1 (hw.2 false)
  · intro hw
    refine ⟨?_, fun b => (key b).2 hw⟩
    rintro (i | e)
    · obtain ⟨h0, h1, h2, -⟩ := hw
      match i with
      | ⟨0, _⟩ => exact h0
      | ⟨1, _⟩ => exact h1
      | ⟨2, _⟩ => exact h2
    · exact e.elim

/-- The labelling `(1, 1, 0)` of the theta graph at `r = 3`: sum `2 ≤ 2r − 4 = 2`, even, the
triangle inequalities hold.
See more: Freedman, Walker and Wang, Quantum SU(2) faithfully detects mapping class groups modulo
center, §2, Fact 2.6, pdf p. 9.
Catalogue: qt-con-colouring-basis-vector. -/
def thetaOneOneZero : theta.AdmissibleLabelling 3 :=
  ⟨fun x => Sum.elim (fun i : Fin 3 => if i = 2 then 0 else 1) (fun e => e.elim) x,
    (theta_isAdmissibleLabelling_iff 3 _).2 (by
      unfold QuantumGroup.IsAdmissibleColorTriple QuantumGroup.levelColors
      decide)⟩

/-- The labelling `(1, 1, 0)` is no labelling of the SO(3) reading ⸤even labels⸥: its
labels are not all even, yet it is admissible in the print's SU(2) regime.
See more: Freedman, Walker and Wang, Quantum SU(2) faithfully detects mapping class groups modulo
center, §2, Fact 2.6, pdf p. 9.
Catalogue: qt-con-colouring-basis-vector. -/
theorem thetaOneOneZero_odd_label : thetaOneOneZero.1 (.inl (0 : Fin 3)) = 1 := rfl

/-- Non-example: `(1, 1, 1)` on the theta graph at `r = 4` is not admissible: the sum `3` is odd
(Fact 2.4 (b)), though the triangle inequalities hold and `3 ≤ 2r − 4 = 4`.
See more: Freedman, Walker and Wang, Quantum SU(2) faithfully detects mapping class groups modulo
center, §2, Fact 2.4, pdf p. 6.
Catalogue: qt-con-colouring-basis-vector. -/
theorem theta_not_admissible_odd :
    ¬ theta.IsAdmissibleLabelling 4 (Sum.elim (fun _ => 1) fun e => e.elim) := by
  rw [theta_isAdmissibleLabelling_iff]
  unfold QuantumGroup.IsAdmissibleColorTriple QuantumGroup.levelColors
  decide

/-- Non-example: `(2, 2, 2)` on the theta graph at `r = 4` is not admissible: sum `6` exceeds
`2r − 4 = 4` (Fact 2.4 (c)), though each label lies in `0, …, r − 2` and the sum is even.
See more: Freedman, Walker and Wang, Quantum SU(2) faithfully detects mapping class groups modulo
center, §2, Fact 2.4, pdf p. 6.
Catalogue: qt-con-colouring-basis-vector. -/
theorem theta_not_admissible_sum :
    ¬ theta.IsAdmissibleLabelling 4 (Sum.elim (fun _ => 2) fun e => e.elim) := by
  rw [theta_isAdmissibleLabelling_iff]
  unfold QuantumGroup.IsAdmissibleColorTriple QuantumGroup.levelColors
  decide

/-- Non-example: `(2, 0, 0)` on the theta graph at `r = 4` is not admissible: the triangle
inequality `2 ≤ 0 + 0` fails (Fact 2.4 (a)), though the sum is even and at most `2r − 4`.
See more: Freedman, Walker and Wang, Quantum SU(2) faithfully detects mapping class groups modulo
center, §2, Fact 2.4, pdf p. 6.
Catalogue: qt-con-colouring-basis-vector. -/
theorem theta_not_admissible_triangle :
    ¬ theta.IsAdmissibleLabelling 4
      (Sum.elim (fun i : Fin 3 => if i = 0 then 2 else 0) fun e => e.elim) := by
  rw [theta_isAdmissibleLabelling_iff]
  unfold QuantumGroup.IsAdmissibleColorTriple QuantumGroup.levelColors
  decide

/-- The labelling `(1, 1, 2)` of the theta graph is admissible at `r = 4` (sum `4 = 2r − 4`)
and not at `r = 3` (the label `2` exceeds `r − 2 = 1`).
See more: Freedman, Walker and Wang, Quantum SU(2) faithfully detects mapping class groups modulo
center, §2, Fact 2.6, pdf p. 9.
Catalogue: qt-con-colouring-basis-vector. -/
theorem theta_oneOneTwo :
    theta.IsAdmissibleLabelling 4
        (Sum.elim (fun i : Fin 3 => if i = 2 then 2 else 1) fun e => e.elim) ∧
      ¬ theta.IsAdmissibleLabelling 3
        (Sum.elim (fun i : Fin 3 => if i = 2 then 2 else 1) fun e => e.elim) := by
  rw [theta_isAdmissibleLabelling_iff, theta_isAdmissibleLabelling_iff]
  unfold QuantumGroup.IsAdmissibleColorTriple QuantumGroup.levelColors
  decide

/-- The theta graph has exactly four admissible labellings at `r = 3`: `(0, 0, 0)`, `(1, 1, 0)`,
`(1, 0, 1)`, `(0, 1, 1)` (labels `0, 1`; `(1, 1, 1)` has odd sum).
See more: Freedman, Walker and Wang, Quantum SU(2) faithfully detects mapping class groups modulo
center, §2, Fact 2.6, pdf p. 9.
Catalogue: qt-con-colouring-basis-vector. -/
theorem card_theta_admissibleLabelling_three : Nat.card (theta.AdmissibleLabelling 3) = 4 := by
  let P : (Fin 3 → ℕ) → Prop := fun t => QuantumGroup.IsAdmissibleColorTriple 3 (t 0) (t 1) (t 2)
  let F : Finset (Fin 3 → ℕ) :=
    (Fintype.piFinset fun _ : Fin 3 => Finset.range 2).filter fun t =>
      t 0 + t 1 + t 2 ≤ 2 ∧ Even (t 0 + t 1 + t 2) ∧ t 2 ≤ t 0 + t 1 ∧ t 0 ≤ t 1 + t 2 ∧
        t 1 ≤ t 2 + t 0
  have hPF : ∀ t, P t ↔ t ∈ F := by
    intro t
    simp only [P, F, QuantumGroup.IsAdmissibleColorTriple, QuantumGroup.levelColors,
      Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range]
    constructor
    · rintro ⟨h0, h1, h2, hk, hi, hj, he, hs⟩
      refine ⟨fun i => ?_, by omega, he, hk, hi, hj⟩
      match i with
      | ⟨0, _⟩ => exact h0
      | ⟨1, _⟩ => exact h1
      | ⟨2, _⟩ => exact h2
    · rintro ⟨hr, hs, he, hk, hi, hj⟩
      exact ⟨hr 0, hr 1, hr 2, hk, hi, hj, he, by omega⟩
  let f : theta.AdmissibleLabelling 3 ≃ {t : Fin 3 → ℕ // t ∈ F} :=
    { toFun := fun w => ⟨fun i => w.1 (.inl i),
        (hPF _).1 ((theta_isAdmissibleLabelling_iff 3 w.1).1 w.2)⟩
      invFun := fun t => ⟨Sum.elim t.1 fun e => e.elim,
        (theta_isAdmissibleLabelling_iff 3 _).2 ((hPF _).2 t.2)⟩
      left_inv := by
        rintro ⟨w, hw⟩
        apply Subtype.ext
        funext x
        rcases x with i | e
        · rfl
        · exact e.elim
      right_inv := fun t => rfl }
  rw [Nat.card_congr f, Nat.card_eq_fintype_card, Fintype.card_coe]
  decide

/-- The theta graph is at most trivalent: three edge ends meet at each vertex.
See more: Freedman, Walker and Wang, Quantum SU(2) faithfully detects mapping class groups modulo
center, §2, Fact 2.6, pdf p. 9.
Catalogue: qt-con-colouring-basis-vector. -/
theorem theta_isAtMostTrivalent : theta.IsAtMostTrivalent := by
  intro (v : Bool)
  change Set.ncard {h : Fin 3 × Bool | (bif h.2 then true else false) = v} ≤ 3
  have hs : {h : Fin 3 × Bool | (bif h.2 then true else false) = v} =
      Set.range fun e : Fin 3 => (e, v) := by
    ext ⟨e, b⟩
    cases b <;> cases v <;> simp
  rw [hs, Set.ncard_range_of_injective (fun e e' h => (Prod.mk.inj h).1),
    Nat.card_eq_fintype_card, Fintype.card_fin]

/-- The figure-eight graph: one vertex and two edges, each beginning and ending at it; the ends
of edge `e` are numbered `2e + 1` (beginning) and `2e + 2` (end). Four edge ends meet at the
vertex.
See more: Freedman, Walker and Wang, Quantum SU(2) faithfully detects mapping class groups modulo
center, §2, Fact 2.6, pdf p. 9.
Catalogue: qt-con-colouring-basis-vector. -/
def figureEight : SikoraGraph where
  V := Unit
  E := Fin 2
  L := Empty
  src _ := ()
  tgt _ := ()
  incidenceIndex h := 2 * h.1.val + (if h.2 then 2 else 1)
  incidenceIndex_bijOn v := by
    have hs : {h : Fin 2 × Bool | (bif h.2 then () else ()) = v} = Set.univ :=
      Set.eq_univ_of_forall fun _ => Subsingleton.elim _ _
    rw [hs, Set.ncard_univ, Nat.card_eq_fintype_card]
    simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, Nat.reduceMul]
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨e, b⟩ -
      have := e.2
      cases b <;> simp only [Set.mem_Icc, Bool.false_eq_true, if_false, if_true] <;> omega
    · rintro ⟨e, b⟩ - ⟨e', b'⟩ - h
      have := e.2
      have := e'.2
      cases b <;> cases b' <;>
        simp only [Bool.false_eq_true, if_false, if_true] at h <;>
        first
        | (simp only [Prod.mk.injEq, and_true]; exact Fin.ext (by omega))
        | omega
    · intro n hn
      simp only [Set.mem_Icc] at hn
      obtain ⟨h1, h4⟩ := hn
      interval_cases n
      · exact ⟨((0 : Fin 2), false), Set.mem_univ _, rfl⟩
      · exact ⟨((0 : Fin 2), true), Set.mem_univ _, rfl⟩
      · exact ⟨((1 : Fin 2), false), Set.mem_univ _, rfl⟩
      · exact ⟨((1 : Fin 2), true), Set.mem_univ _, rfl⟩

/-- Non-example: the figure-eight graph is not at most trivalent. Its vertex meets two edges but
four edge ends: a reading that counted the edges at a vertex, not their ends, would pass it.
See more: Freedman, Walker and Wang, Quantum SU(2) faithfully detects mapping class groups modulo
center, §2, Fact 2.6, pdf p. 9.
Catalogue: qt-con-colouring-basis-vector. -/
theorem figureEight_not_isAtMostTrivalent : ¬ figureEight.IsAtMostTrivalent := by
  intro h
  have h3 := h ()
  change Set.ncard {h : Fin 2 × Bool | (bif h.2 then () else ()) = ()} ≤ 3 at h3
  have hs : {h : Fin 2 × Bool | (bif h.2 then () else ()) = ()} = Set.univ :=
    Set.eq_univ_of_forall fun _ => Subsingleton.elim _ _
  rw [hs, Set.ncard_univ, Nat.card_eq_fintype_card] at h3
  simp at h3

end ColouringBasisVectorSanity
