/-
Tests for polygonal presentations.
-/
import Canon.Lemmas.Links2.PolygonPresentation.Sphere
import Canon.Lemmas.Links2.PolygonPresentation.Surface
import Canon.Published2.PolygonPresentation
import Canon.Published2.PolygonalPresentation
import Canon.Skein.Surface.SimpleDiagram
import Canon.Surface.Nonorientable

/-!
# Tests for polygonal presentations

A space with a polygonal presentation is a closed surface, and the Euler number of the presentation
is the Euler characteristic of the space.  Polygonal presentations are the realisations of words in
which every letter occurs twice.  Examples: the closed surfaces of the library, orientable and not,
with their Euler numbers.  The line has no polygonal presentation, and neither have two spheres that
touch in a point.
-/

namespace Published2.PolygonPresentationSanity

open Set Topology unitInterval PolygonPresentation

section General

variable {X : Type*} [TopologicalSpace X] (P : PolygonPresentation X)

include P in
/-- Property. A space with a polygonal presentation is a closed surface. -/
theorem isClosedManifold : TopManifold.IsClosedManifold 2 X :=
  P.isClosedManifold

/-- Property. The Euler number of a polygonal presentation is the Euler characteristic of the space,
so it is the same for all presentations. -/
theorem eulerNumber_eq_eulerCharacteristic {X : Type} [TopologicalSpace X]
    (P : PolygonPresentation X) : P.eulerNumber = AlgebraicTopology.eulerCharacteristic X :=
  P.eulerNumber_eq_eulerCharacteristic

/-- Property. The number of sides is even. -/
theorem even_card_sides : Even (Nat.card (Σ f, Fin (P.numSides f))) := by
  classical
  have := P.finite_face
  have := Fintype.ofFinite (Σ f, Fin (P.numSides f))
  by_contra h
  rw [even_iff_two_dvd, Nat.card_eq_fintype_card] at h
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h2 : Function.Involutive.toPerm P.pair P.pair_pair ^ 2 ^ 1 = 1 :=
    Equiv.ext fun s => P.pair_pair s
  obtain ⟨s, hs⟩ := Equiv.Perm.exists_fixed_point_of_prime h h2
  exact P.pair_ne s hs

/-- Link. The space is the quotient of the polygons by the gluing of their sides. -/
theorem exists_homeomorph_quot :
    ∃ e : Quot (fun a b => ∃ s t, a = sidePoint s t ∧
        b = sidePoint (P.pair s) (cond (P.isParallel s) t (σ t))) ≃ₜ X,
      ∀ a, e (Quot.mk _ a) = P.map a :=
  ⟨P.homeomorph, fun _ => isQuotientMap_quot_mk.homeomorphOfKerEq_apply P.isQuotientMap_map _ _⟩

/-- Link. Every polygonal presentation is obtained from words in which every letter labels exactly
two sides: its space is their realisation. -/
theorem exists_polygonalPresentation :
    ∃ (L : Type) (W : PolygonalPresentation P.Face L) (e : W.Realisation ≃ₜ X),
      (∀ f, (W.word f).length = P.numSides f) ∧
      (∀ s : W.Side, ∃! s' : W.Side, s' ≠ s ∧ s'.label.1 = s.label.1) ∧
      ∀ a, e (Quot.mk _ a) = P.map a := by
  classical
  -- the letters are the pairs of glued sides
  let r : Setoid (Σ f, Fin (P.numSides f)) :=
    { r := fun s s' => s' = s ∨ s' = P.pair s
      iseqv :=
        { refl := fun s => Or.inl rfl
          symm := by
            rintro s _ (rfl | rfl)
            · exact Or.inl rfl
            · exact Or.inr (P.pair_pair s).symm
          trans := by
            rintro s _ _ (rfl | rfl) (rfl | rfl)
            · exact Or.inl rfl
            · exact Or.inr rfl
            · exact Or.inr rfl
            · exact Or.inl (P.pair_pair s) } }
  have hr {s s'} : (Quotient.mk r s' = Quotient.mk r s) ↔ s' = s ∨ s' = P.pair s :=
    ⟨fun h => Quotient.exact h.symm, fun h => (Quotient.sound (s := r) h).symm⟩
  let sign (s : Σ f, Fin (P.numSides f)) : Bool :=
    P.isParallel s || decide ((Quotient.mk r s).out = s)
  have hsign (s) : sign (P.pair s) = (P.isParallel s == sign s) := by
    have h1 : Quotient.mk r (P.pair s) = Quotient.mk r s := hr.2 (Or.inr rfl)
    simp only [sign, h1, P.isParallel_pair]
    rcases hr.1 (Quotient.mk r s).out_eq with h | h
    · have h2 : s ≠ P.pair s := (P.pair_ne s).symm
      cases P.isParallel s <;> simp [h, h2]
    · have h2 : P.pair s ≠ s := P.pair_ne s
      cases P.isParallel s <;> simp [h, h2]
  let W : PolygonalPresentation P.Face (Quotient r) :=
    { word := fun f => List.ofFn fun k : Fin (P.numSides f) => (Quotient.mk r ⟨f, k⟩, sign ⟨f, k⟩)
      word_ne_nil := fun f h => by
        have h1 := congrArg List.length h
        have h2 := P.two_le_numSides f
        simp at h1
        omega }
  have hlen (f) : (W.word f).length = P.numSides f := List.length_ofFn
  let c : W.Side ≃ Σ f, Fin (P.numSides f) := Equiv.sigmaCongrRight fun f => finCongr (hlen f)
  have hlabel (s : W.Side) : s.label = (Quotient.mk r (c s), sign (c s)) := List.getElem_ofFn ..
  have hpoint (s : W.Side) (t : I) : s.point t = sidePoint (c s) t := by
    refine Sigma.ext rfl (heq_of_eq (Subtype.ext (congrArg (fun x => (Circle.exp x : ℂ)) ?_)))
    rw [← mul_div_assoc]
    exact congrArg (fun n : ℕ => 2 * Real.pi * (s.2 + t) / n) (hlen s.1)
  have hglue {x y} (h : Glued P.pair P.isParallel x y) : W.Glue x y := by
    obtain ⟨s, t, rfl, rfl⟩ := h
    obtain ⟨s, rfl⟩ := c.surjective s
    obtain ⟨s', hs'⟩ := c.surjective (P.pair (c s))
    have h1 : Quotient.mk r (c s') = Quotient.mk r (c s) := hr.2 (Or.inr hs')
    have h2 := hsign (c s)
    rw [← hs', ← hpoint, ← hpoint]
    cases hs : P.isParallel (c s)
    · refine .inverse s s' ?_ t t.2
      rw [hlabel, hlabel, h1, hs', h2, hs]
      simp
    · refine .same s s' ?_ t t.2
      rw [hlabel, hlabel, h1, hs', h2, hs]
      simp
  have hglue' {x y} (h : W.Glue x y) : Relation.EqvGen (Glued P.pair P.isParallel) x y := by
    obtain ⟨s, s', h, t, ht⟩ | ⟨s, s', h, t, ht⟩ := h <;> rw [hlabel, hlabel] at h <;>
      obtain ⟨h1, h2⟩ := Prod.mk.inj h <;> lift t to I using ht <;>
      rcases hr.1 h1.symm with hs | hs
    · rw [hpoint, hpoint, hs]
      exact .refl _
    · rw [hs, hsign] at h2
      have h3 : P.isParallel (c s) = true := by
        revert h2
        cases P.isParallel (c s) <;> simp
      refine .rel _ _ ⟨c s, t, hpoint s t, ?_⟩
      rw [h3, ← hs]
      exact hpoint s' t
    · rw [hs] at h2
      simp at h2
    · rw [hs, hsign] at h2
      have h3 : P.isParallel (c s) = false := by
        revert h2
        cases P.isParallel (c s) <;> simp
      refine .rel _ _ ⟨c s, t, hpoint s t, ?_⟩
      rw [h3, ← hs]
      exact hpoint s' (σ t)
  refine ⟨Quotient r, W, isQuotientMap_quot_mk.homeomorphOfKerEq P.isQuotientMap_map fun x y => ?_,
    hlen, fun s => ?_, fun a => isQuotientMap_quot_mk.homeomorphOfKerEq_apply _ _ _⟩
  · rw [P.map_eq_map_iff]
    exact ⟨fun h => (Relation.EqvGen.is_equivalence _).eqvGen_iff.1
        ((Quot.eqvGen_exact h).mono fun _ _ => hglue'),
      fun h => Quot.eqvGen_sound (h.mono fun _ _ => hglue)⟩
  · obtain ⟨s', hs'⟩ := c.surjective (P.pair (c s))
    refine ⟨s', ⟨fun h => P.pair_ne (c s) (hs'.symm.trans (congrArg c h)), ?_⟩, fun q hq => ?_⟩
    · rw [hlabel, hlabel]
      exact hr.2 (Or.inr hs')
    · obtain ⟨hq1, hq2⟩ := hq
      rw [hlabel, hlabel] at hq2
      exact c.injective (((hr.1 hq2).resolve_left fun h => hq1 (c.injective h)).trans hs'.symm)

end General

/-- The points on a side of a combinatorial presentation. -/
private theorem point_eq {ι : Type} {L : Type*} {W : PolygonalPresentation ι L} (s : W.Side)
    (t : I) : s.point t = sidePoint (n := fun i => (W.word i).length) s t := by
  refine Sigma.ext rfl (heq_of_eq (Subtype.ext ?_))
  show (Circle.exp _ : ℂ) = Circle.exp _
  rw [mul_div_assoc]

/-- Link. The words of a combinatorial presentation in which every letter labels exactly two sides
present their realisation. -/
theorem exists_of_polygonalPresentation {ι : Type} {L : Type*} [Finite ι]
    (W : PolygonalPresentation ι L) (h2 : ∀ i, 2 ≤ (W.word i).length)
    (h : ∀ s : W.Side, ∃! s' : W.Side, s' ≠ s ∧ s'.label.1 = s.label.1) :
    ∃ (Q : PolygonPresentation W.Realisation) (e : Q.Face ≃ ι),
      (∀ f, Q.numSides f = (W.word (e f)).length) ∧ ∀ f z, Q.map ⟨f, z⟩ = Quot.mk _ ⟨e f, z⟩ := by
  choose pair hp hu using h
  have hpair (s : W.Side) : pair (pair s) = s := (hu _ _ ⟨(hp s).1.symm, (hp s).2.symm⟩).symm
  let b (s : W.Side) : Bool := (pair s).label.2 == s.label.2
  have hb (s : W.Side) : b (pair s) = b s := by
    simp only [b, hpair]
    exact Bool.beq_comm
  have h1 {x y} (h : Glued pair b x y) : W.Glue x y := by
    obtain ⟨s, t, rfl, rfl⟩ := h
    rw [← point_eq, ← point_eq]
    cases hs : b s
    · exact .inverse s (pair s) (Prod.ext (hp s).2.symm
        (Bool.eq_not_of_ne fun h => by simp [b, h] at hs)) t t.2
    · exact .same s (pair s) (Prod.ext (hp s).2.symm (eq_of_beq hs).symm) t t.2
  have h3 {x y} (h : W.Glue x y) : Relation.EqvGen (Glued pair b) x y := by
    obtain ⟨s, s', h, t, ht⟩ | ⟨s, s', h, t, ht⟩ := h
    · by_cases hs : s' = s
      · exact hs ▸ .refl _
      · obtain rfl := hu s s' ⟨hs, congrArg Prod.fst h.symm⟩
        refine .rel _ _ ⟨s, ⟨t, ht⟩, point_eq s ⟨t, ht⟩, ?_⟩
        have : b s = true := by simp [b, h]
        rw [this]
        exact point_eq _ ⟨t, ht⟩
    · have hs : s' ≠ s := fun hs => by
        have := congrArg Prod.snd h
        rw [hs] at this
        simp at this
      obtain rfl := hu s s' ⟨hs, (congrArg Prod.fst h).symm⟩
      refine .rel _ _ ⟨s, ⟨t, ht⟩, point_eq s ⟨t, ht⟩, ?_⟩
      have : b s = false := by simp [b, h]
      rw [this]
      exact point_eq _ (σ ⟨t, ht⟩)
  exact ⟨{
    Face := ι
    finite_face := inferInstance
    numSides i := (W.word i).length
    two_le_numSides := h2
    pair := pair
    pair_pair := hpair
    pair_ne s := (hp s).1
    isParallel := b
    isParallel_pair := hb
    map := Quot.mk _
    isQuotientMap_map := isQuotientMap_quot_mk
    map_eq_map_iff x y := ⟨fun h => (Relation.EqvGen.is_equivalence _).eqvGen_iff.1
        ((Quot.eqvGen_exact h).mono fun _ _ => h3),
      fun h => Quot.eqvGen_sound (h.mono fun _ _ => h1)⟩ }, Equiv.refl ι, fun _ => rfl,
    fun _ _ => rfl⟩

/-- The partner of a side in the word `a₁ a₁ a₂ a₂ ⋯ a_g a_g`. -/
private def crosscapPair {g : ℕ} (k : Fin (2 * g)) : Fin (2 * g) :=
  ⟨if (k : ℕ) % 2 = 0 then k + 1 else k - 1, by split <;> omega⟩

/-- Example. The closed non-orientable surface of genus `g` is a polygon with `2 g` sides, and its
Euler number is `2 - g`. -/
theorem exists_of_isNonorientableOfGenus {S : Type*} [TopologicalSpace S] {g : ℕ}
    (h : Surface.IsNonorientableOfGenus S g) :
    ∃ P : PolygonPresentation S, Nat.card P.Face = 1 ∧ (∀ f, P.numSides f = 2 * g) ∧
      (∀ s, P.isParallel s = true) ∧ P.eulerNumber = 2 - g := by
  obtain ⟨hg, f, hf, hfe⟩ := h
  have hg' : (g : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hg.ne'
  have hpair (k : Fin (2 * g)) : crosscapPair (crosscapPair k) = k := by
    refine Fin.ext ?_
    simp only [crosscapPair]
    split_ifs <;> omega
  have hne (k : Fin (2 * g)) : crosscapPair k ≠ k := by
    refine fun h => absurd (congrArg Fin.val h) ?_
    simp only [crosscapPair]
    split_ifs <;> omega
  have hedge (k : Fin (2 * g)) (t : I) :
      (edge k t : ℂ) = Circle.exp (Real.pi * ((k : ℕ) + t) / g) := by
    refine congrArg (fun x => (Circle.exp x : ℂ)) ?_
    show 2 * Real.pi * ((k : ℕ) + t) / ((2 * g : ℕ) : ℝ) = _
    push_cast
    field_simp
  have key (k : Fin (2 * g)) (hk : (k : ℕ) % 2 = 0) (t : I) :
      Surface.CrosscapRel g (edge k t) (edge (crosscapPair k) t) := by
    have h2 : ((k : ℕ) : ℝ) = 2 * ((k / 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : (k : ℕ) = _)
    refine ⟨⟨k / 2, by omega⟩, t, t.2, ?_, ?_⟩
    · rw [hedge, h2]
    · have h3 : ((crosscapPair k : ℕ) : ℝ) = 2 * ((k / 2 : ℕ) : ℝ) + 1 := by
        exact_mod_cast (by simp only [crosscapPair, hk, if_true]; omega : (crosscapPair k : ℕ) = _)
      rw [hedge, h3]
  have h1 {z w} (h : GluedEdge (m := 2 * g) crosscapPair (fun _ => true) z w) :
      Relation.EqvGen (Surface.CrosscapRel g) z w := by
    obtain ⟨k, t, rfl, rfl⟩ := h
    by_cases hk : (k : ℕ) % 2 = 0
    · exact .rel _ _ (key k hk t)
    · have h := key (crosscapPair k) (by simp only [crosscapPair, hk, if_false]; omega) t
      rw [hpair] at h
      exact .symm _ _ (.rel _ _ h)
  have h2 {z w} (h : Surface.CrosscapRel g z w) :
      GluedEdge (m := 2 * g) crosscapPair (fun _ => true) z w := by
    obtain ⟨j, s, hs, hz, hw⟩ := h
    let k : Fin (2 * g) := ⟨2 * j, by omega⟩
    refine ⟨k, ⟨s, hs⟩, Subtype.ext ?_, Subtype.ext ?_⟩
    · rw [hz, hedge]
      simp [k]
    · have h3 : ((crosscapPair k : ℕ) : ℝ) = 2 * ((j : ℕ) : ℝ) + 1 := by
        exact_mod_cast (by simp [crosscapPair, k] : (crosscapPair k : ℕ) = _)
      rw [hw]
      exact ((hedge _ _).trans (by rw [h3]; rfl)).symm
  have h (z w) :
      f z = f w ↔ Relation.EqvGen (GluedEdge (m := 2 * g) crosscapPair fun _ => true) z w :=
    (hfe z w).trans ⟨fun h => h.mono fun _ _ => h2, fun h =>
      (Relation.EqvGen.is_equivalence _).eqvGen_iff.1 (h.mono fun _ _ => h1)⟩
  have h0 : 0 < 2 * g := by omega
  have hx (n : ℕ) (hn : n < 2 * g) : f (edge ⟨n, hn⟩ 0) = f (edge ⟨0, h0⟩ 0) := by
    have h1 (k : Fin (2 * g)) (t : I) : f (edge (crosscapPair k) t) = f (edge k t) :=
      ((h _ _).2 (.rel _ _ ⟨k, t, rfl, rfl⟩)).symm
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [← ih (by omega)]
      by_cases hk : n % 2 = 0
      · rw [← h1 ⟨n, by omega⟩]
        congr 2
        exact Fin.ext (by simp [crosscapPair, hk])
      · rw [← edge_one (k := ⟨n, by omega⟩) rfl, ← h1, edge_one (k' := ⟨n, by omega⟩)]
        simp only [crosscapPair, hk, if_false]
        omega
  refine ⟨onePolygon (by omega) hpair hne (fun _ => rfl) hf h, Nat.card_unique (α := Unit),
    fun _ => rfl, fun _ => rfl, ?_⟩
  have : Nonempty (Fin (2 * g)) := ⟨⟨0, h0⟩⟩
  rw [eulerNumber_onePolygon, range_eq_singleton fun k : Fin (2 * g) => hx k k.2, ncard_singleton]
  push_cast
  omega

/-- The partner of a side in the word `a b a⁻¹ b⁻¹ ⋯`. -/
private def handlePair {g : ℕ} (k : Fin (4 * g)) : Fin (4 * g) :=
  ⟨if (k : ℕ) % 4 < 2 then k + 2 else k - 2, by split <;> omega⟩

/-- The code by which the library glues the sides of the polygon with `4 g` sides. -/
private theorem polygonCode_edge {g : ℕ} (k : Fin (4 * g)) {t : I} (ht : t ≠ 1) :
    Canon.Skein.polygonCode g (edge k t) = .inr (if t = 0 then none else
      some ((k : ℕ) / 4, (k : ℕ) % 2 == 1, if (k : ℕ) % 4 < 2 then (t : ℝ) else 1 - t)) := by
  have hg : 0 < g := by have := k.2; omega
  have hg' : (0 : ℝ) < 4 * g := by positivity
  have ht1 : (t : ℝ) < 1 := lt_of_le_of_ne t.2.2 fun h => ht (Subtype.ext h)
  have hk : ((k : ℕ) : ℝ) + 1 ≤ 4 * g := by exact_mod_cast k.2
  have hkt : 0 ≤ ((k : ℕ) : ℝ) + t := add_nonneg (Nat.cast_nonneg _) t.2.1
  have hu : 4 * g * Int.fract (Complex.arg (edge k t) / (2 * Real.pi)) = (k : ℕ) + t := by
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (Circle.exp_arg
      (Circle.exp (2 * Real.pi * ((k : ℕ) + t) / ((4 * g : ℕ) : ℝ))))
    have h1 : Complex.arg (edge k t) / (2 * Real.pi) = ((k : ℕ) + t) / (4 * g) + m := by
      refine (congrArg (· / (2 * Real.pi)) hm).trans ?_
      push_cast
      field_simp
    rw [h1, Int.fract_add_intCast, Int.fract_eq_self.2 ⟨div_nonneg hkt hg'.le,
      (div_lt_one hg').2 (by linarith)⟩, mul_div_cancel₀ _ hg'.ne']
  have hfr : Int.fract (((k : ℕ) : ℝ) + t) = t := by
    rw [Int.fract_natCast_add, Int.fract_eq_self.2 ⟨t.2.1, ht1⟩]
  have hfl : ⌊((k : ℕ) : ℝ) + t⌋₊ = k := by
    rw [Nat.floor_eq_iff hkt]
    constructor <;> linarith [t.2.1]
  have hn : ¬ ‖(edge k t : ℂ)‖ < 1 := (norm_sidePoint _ _).not_lt
  rw [Canon.Skein.polygonCode, if_neg hn, Canon.Skein.polygonEdgeCode]
  have h0 : (t : ℝ) = 0 ↔ t = 0 := ⟨fun h => Subtype.ext h, fun h => h ▸ rfl⟩
  simp only [hu, hfr, hfl, h0]

/-- The corners have no code of their own. -/
private theorem polygonCode_corner {g : ℕ} (k : Fin (4 * g)) {t : I} (ht : t = 0 ∨ t = 1) :
    Canon.Skein.polygonCode g (edge k t) = .inr none := by
  obtain ⟨k', h⟩ := exists_edge_eq_corner k ht
  rw [h, polygonCode_edge k' zero_ne_one, if_pos rfl]

/-- Glued sides have the same letter, and one of them the exponent `-1`. -/
private theorem handlePair_data {g : ℕ} (k : Fin (4 * g)) : (handlePair k : ℕ) / 4 = k / 4 ∧
    (handlePair k : ℕ) % 2 = k % 2 ∧ ((handlePair k : ℕ) % 4 < 2 ↔ ¬ (k : ℕ) % 4 < 2) := by
  simp only [handlePair]
  split_ifs <;> omega

/-- Sides with the same letter are equal or glued. -/
private theorem eq_or_eq_handlePair {g : ℕ} {k k' : Fin (4 * g)} (h : (k : ℕ) / 4 = k' / 4)
    (h' : (k : ℕ) % 2 = k' % 2) : k' = k ∧ ((k' : ℕ) % 4 < 2 ↔ (k : ℕ) % 4 < 2) ∨
      k' = handlePair k ∧ ((k' : ℕ) % 4 < 2 ↔ ¬ (k : ℕ) % 4 < 2) := by
  rw [Fin.ext_iff, Fin.ext_iff]
  simp only [handlePair]
  split_ifs <;> omega


/-- The gluing makes all corners one point. -/
private theorem eqvGen_corner {g : ℕ} : ∀ (n : ℕ) (hn : n < 4 * g),
    Relation.EqvGen (GluedEdge (m := 4 * g) handlePair fun _ => false)
      (edge (⟨n, hn⟩ : Fin (4 * g)) 0) (edge (⟨0, by omega⟩ : Fin (4 * g)) 0) := by
  set R := Relation.EqvGen (GluedEdge (m := 4 * g) handlePair fun _ => false)
  let c (n : ℕ) (hn : n < 4 * g) : Metric.closedBall (0 : ℂ) 1 := edge (⟨n, hn⟩ : Fin (4 * g)) 0
  have hR {x y z} (h : R x y) (h' : R y z) : R x z := h.trans _ _ _ h'
  -- the ends of two glued sides
  have hside (k : ℕ) (hk : k % 4 < 2) (h : k + 3 < 4 * g) :
      R (c k (by omega)) (c (k + 3) h) := by
    refine .rel _ _ ⟨⟨k, by omega⟩, 0, rfl, ?_⟩
    rw [cond_false, unitInterval.symm_zero, edge_one (k' := (⟨k + 3, h⟩ : Fin (4 * g)))]
    simp [handlePair, hk]
  have hside' (k : ℕ) (hk : k % 4 < 2) (h : k + 2 < 4 * g) :
      R (c (k + 1) (by omega)) (c (k + 2) h) := by
    refine .rel _ _ ⟨⟨k, by omega⟩, 1, (edge_one rfl).symm, ?_⟩
    rw [cond_false, unitInterval.symm_one]
    exact congrArg (fun k => edge k 0) (Fin.ext (by simp [handlePair, hk]))
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    obtain rfl | h0 := Nat.eq_zero_or_pos n
    · exact .refl _
    obtain ⟨m, hm, rfl | rfl | rfl | rfl⟩ : ∃ m, m % 4 = 0 ∧
        (n = m + 1 ∨ n = m + 2 ∨ n = m + 3 ∨ n = m + 4) := ⟨4 * ((n - 1) / 4), by omega, by omega⟩
    · exact hR (hside' m (by omega) (by omega)) (hR (hside' (m + 1) (by omega) (by omega))
        (hR (hside m (by omega) (by omega)).symm (ih m (by omega) _)))
    · exact hR (hside' (m + 1) (by omega) (by omega))
        (hR (hside m (by omega) (by omega)).symm (ih m (by omega) _))
    · exact hR (hside m (by omega) (by omega)).symm (ih m (by omega) _)
    · exact hR (hside (m + 1) (by omega) (by omega)).symm (ih (m + 1) (by omega) _)

/-- Points with the same code are equal, or correspond on glued sides, or are corners. -/
private theorem eq_or_of_polygonCode_eq {g : ℕ} (hg : 0 < g) {z w : Canon.Skein.Disc}
    (h : Canon.Skein.polygonCode g z = Canon.Skein.polygonCode g w) :
    z = w ∨ GluedEdge (m := 4 * g) handlePair (fun _ => false) z w ∨
      ∃ k k' : Fin (4 * g), z = edge k 0 ∧ w = edge k' 0 := by
  have hcode {z : Canon.Skein.Disc} (hz : ‖(z : ℂ)‖ < 1) :
      Canon.Skein.polygonCode g z = .inl (z : ℂ) := if_pos hz
  have hcode' {z : Canon.Skein.Disc} (hz : ‖(z : ℂ)‖ = 1) :
      Canon.Skein.polygonCode g z = .inr (Canon.Skein.polygonEdgeCode g z) := if_neg hz.not_lt
  rcases (mem_closedBall_zero_iff.1 z.2).lt_or_eq with hz | hz <;>
    rcases (mem_closedBall_zero_iff.1 w.2).lt_or_eq with hw | hw
  · rw [hcode hz, hcode hw] at h
    exact Or.inl (Subtype.ext (Sum.inl.inj h))
  · rw [hcode hz, hcode' hw] at h
    exact absurd h Sum.inl_ne_inr
  · rw [hcode hw, hcode' hz] at h
    exact absurd h Sum.inr_ne_inl
  have hm : 4 * g ≠ 0 := by omega
  obtain ⟨k, t, rfl⟩ := exists_edge_eq hm hz
  obtain ⟨k', t', rfl⟩ := exists_edge_eq hm hw
  by_cases ht : t = 0 ∨ t = 1 <;> by_cases ht' : t' = 0 ∨ t' = 1
  · obtain ⟨q, hq⟩ := exists_edge_eq_corner k ht
    obtain ⟨q', hq'⟩ := exists_edge_eq_corner k' ht'
    exact Or.inr (Or.inr ⟨q, q', hq, hq'⟩)
  · rw [polygonCode_corner k ht, polygonCode_edge k' fun h => ht' (Or.inr h),
      if_neg fun h => ht' (Or.inl h)] at h
    exact absurd (Sum.inr.inj h).symm (Option.some_ne_none _)
  · rw [polygonCode_corner k' ht', polygonCode_edge k fun h => ht (Or.inr h),
      if_neg fun h => ht (Or.inl h)] at h
    exact absurd (Sum.inr.inj h) (Option.some_ne_none _)
  · rw [polygonCode_edge k fun h => ht (Or.inr h), if_neg fun h => ht (Or.inl h),
      polygonCode_edge k' fun h => ht' (Or.inr h), if_neg fun h => ht' (Or.inl h)] at h
    obtain ⟨h3, h4⟩ := Prod.mk.inj (Option.some.inj (Sum.inr.inj h))
    obtain ⟨h5, h6⟩ := Prod.mk.inj h4
    have h7 : (k : ℕ) % 2 = (k' : ℕ) % 2 := by
      have h8 := beq_eq_beq.1 h5
      omega
    rcases eq_or_eq_handlePair h3 h7 with ⟨rfl, -⟩ | ⟨rfl, h8⟩
    · refine Or.inl (congrArg _ (Subtype.ext ?_))
      by_cases hk : (k' : ℕ) % 4 < 2
      · rwa [if_pos hk, if_pos hk] at h6
      · rw [if_neg hk, if_neg hk] at h6
        linarith
    · refine Or.inr (Or.inl ⟨k, t, rfl, congrArg _ (Subtype.ext ?_)⟩)
      show (t' : ℝ) = 1 - t
      by_cases hk : (k : ℕ) % 4 < 2
      · rw [if_pos hk, if_neg (h8.not.2 (not_not.2 hk))] at h6
        linarith
      · rw [if_neg hk, if_pos (h8.2 hk)] at h6
        linarith

/-- Example. The closed orientable surface of genus `g ≥ 1` is a polygon with `4 g` sides, and its
Euler number is `2 - 2 g`. -/
theorem exists_closedSurface {g : ℕ} (hg : 0 < g) :
    ∃ P : PolygonPresentation (ClosedSurface g), Nat.card P.Face = 1 ∧ (∀ f, P.numSides f = 4 * g) ∧
      (∀ s, P.isParallel s = false) ∧ P.eulerNumber = 2 - 2 * g := by
  have hpair (k : Fin (4 * g)) : handlePair (handlePair k) = k := by
    refine Fin.ext ?_
    simp only [handlePair]
    split_ifs <;> omega
  have hne (k : Fin (4 * g)) : handlePair k ≠ k := by
    refine fun h => absurd (congrArg Fin.val h) ?_
    simp only [handlePair]
    split_ifs <;> omega
  have hq : IsQuotientMap (Quotient.mk (ClosedSurface.gluing g)) := isQuotientMap_quot_mk
  have hf (z w : Canon.Skein.Disc) : (Quotient.mk (ClosedSurface.gluing g) z = Quotient.mk _ w) ↔
      Canon.Skein.polygonCode g z = Canon.Skein.polygonCode g w := Quotient.eq
  have hσ (t : I) : (σ t = 0 ∨ σ t = 1) ↔ t = 0 ∨ t = 1 := cond_symm_eq_iff false t
  have h1 (k : Fin (4 * g)) (t : I) : Canon.Skein.polygonCode g (edge k t) =
      Canon.Skein.polygonCode g (edge (handlePair k) (σ t)) := by
    by_cases ht : t = 0 ∨ t = 1
    · rw [polygonCode_corner k ht, polygonCode_corner _ ((hσ t).2 ht)]
    · have ht' := (hσ t).not.2 ht
      rw [polygonCode_edge k fun h => ht (Or.inr h), polygonCode_edge _ fun h => ht' (Or.inr h),
        if_neg fun h => ht (Or.inl h), if_neg fun h => ht' (Or.inl h), (handlePair_data k).1,
        (handlePair_data k).2.1, coe_symm_eq]
      by_cases hk : (k : ℕ) % 4 < 2
      · rw [if_pos hk, if_neg ((handlePair_data k).2.2.not.2 (not_not.2 hk)), sub_sub_cancel]
      · rw [if_neg hk, if_pos ((handlePair_data k).2.2.2 hk)]
  have h (z w : Canon.Skein.Disc) : Quotient.mk (ClosedSurface.gluing g) z = Quotient.mk _ w ↔
      Relation.EqvGen (GluedEdge (m := 4 * g) handlePair fun _ => false) z w := by
    rw [hf]
    constructor
    · intro h
      rcases eq_or_of_polygonCode_eq hg h with rfl | h | ⟨k, k', rfl, rfl⟩
      · exact .refl z
      · exact .rel _ _ h
      · exact (eqvGen_corner k k.2).trans _ _ _ (eqvGen_corner k' k'.2).symm
    · refine fun h => (Setoid.ker (Canon.Skein.polygonCode g)).iseqv.eqvGen_iff.1 (h.mono ?_)
      rintro _ _ ⟨k, t, rfl, rfl⟩
      exact h1 k t
  have h0 : 0 < 4 * g := by omega
  have h3 : 2 ≤ 4 * g := by omega
  refine ⟨onePolygon h3 hpair hne (fun _ => rfl) hq h, Nat.card_unique (α := Unit), fun _ => rfl,
    fun _ => rfl, ?_⟩
  have : Nonempty (Fin (4 * g)) := ⟨⟨0, h0⟩⟩
  refine (eulerNumber_onePolygon h3 hpair hne (fun _ => rfl) hq h).trans ?_
  rw [range_eq_singleton (y := Quotient.mk _ (edge ⟨0, h0⟩ 0))
    fun k : Fin (4 * g) => (h _ _).2 (eqvGen_corner k k.2), ncard_singleton]
  push_cast
  omega

/-- Example. The Riemann sphere is a polygon with two sides, which are folded together, and its
Euler number is `2`. -/
theorem exists_sphere :
    ∃ P : PolygonPresentation (OnePoint ℂ), Nat.card P.Face = 1 ∧ (∀ f, P.numSides f = 2) ∧
      (∀ s, P.isParallel s = false) ∧ P.eulerNumber = 2 :=
  ⟨digonSphere, Nat.card_unique (α := Unit), fun _ => rfl, fun _ => rfl, eulerNumber_digonSphere⟩

/-- Example. The line has no polygonal presentation. -/
theorem isEmpty_real : IsEmpty (PolygonPresentation ℝ) :=
  ⟨fun P => not_compactSpace_iff.2 inferInstance P.compactSpace⟩

/-- Example. Two spheres that touch in a point have no polygonal presentation, although each of them
has one: at their common point corners would be glued further than the sides require. The spheres
are the unit spheres with the centres `(0, 0, 1)` and `(0, 0, -1)`. -/
theorem isEmpty_touchingSpheres : IsEmpty (PolygonPresentation
    {p : ℝ × ℝ × ℝ // p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 = 2 * |p.2.2|}) := by
  refine ⟨fun P => ?_⟩
  let x : {p : ℝ × ℝ × ℝ // p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 = 2 * |p.2.2|} := ⟨0, by simp⟩
  -- the two spheres without their common point
  let U (ε : ℝ) : Set {p : ℝ × ℝ × ℝ // p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 = 2 * |p.2.2|} :=
    {p | 0 < ε * p.1.2.2}
  have hU (ε : ℝ) : IsOpen (U ε) := isOpen_lt continuous_const
    (continuous_const.mul (continuous_snd.comp (continuous_snd.comp continuous_subtype_val)))
  have hdisj : Disjoint (U 1) (U (-1)) := Set.disjoint_left.2 fun p hp hp' => by
    simp only [U, mem_ofPred_eq] at hp hp'
    linarith
  have hcover : U 1 ∪ U (-1) ∈ 𝓝[≠] x := by
    filter_upwards [self_mem_nhdsWithin] with p hp
    rcases lt_trichotomy p.1.2.2 0 with h | h | h
    · exact Or.inr (by simpa [U] using h)
    · have h1 : p.1.1 ^ 2 + p.1.2.1 ^ 2 = 0 := by simpa [h] using p.2
      obtain ⟨h2, h3⟩ := (add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)).1 h1
      exact absurd (Subtype.ext (Prod.ext (pow_eq_zero_iff two_ne_zero |>.1 h2)
        (Prod.ext (pow_eq_zero_iff two_ne_zero |>.1 h3) h))) hp
    · exact Or.inl (by simpa [U] using h)
  -- neither of them contains a punctured neighbourhood of it
  have hnot (ε : ℝ) (hε : |ε| = 1) : U ε ∉ 𝓝[≠] x := by
    intro h
    let γ (t : I) : {p : ℝ × ℝ × ℝ // p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 = 2 * |p.2.2|} :=
      ⟨(√(2 * t - t ^ 2), 0, -(ε * t)), by
        have h1 : (0 : ℝ) ≤ 2 * t - t ^ 2 := by nlinarith [t.2.1, t.2.2]
        have h2 : ε ^ 2 = 1 := by rw [← sq_abs, hε, one_pow]
        rw [Real.sq_sqrt h1, abs_neg, abs_mul, hε, abs_of_nonneg t.2.1, neg_sq, mul_pow, h2]
        ring⟩
    have hγ : Continuous γ := by fun_prop
    have h0 : γ 0 = x := Subtype.ext (by simp [γ, x])
    have h1 : γ ⁻¹' insert x (U ε) ∈ 𝓝 0 :=
      hγ.continuousAt.preimage_mem_nhds (h0.symm ▸ insert_mem_nhds_iff.2 h)
    have h2 : ∀ᶠ t in 𝓝[≠] (0 : I), γ t ∈ insert x (U ε) ∧ t ≠ 0 :=
      (show ∀ᶠ t in 𝓝[≠] (0 : I), γ t ∈ insert x (U ε) from mem_nhdsWithin_of_mem_nhds h1).and
        eventually_mem_nhdsWithin
    obtain ⟨t, ht, ht0⟩ := h2.exists
    have ht1 : (0 : ℝ) < t := lt_of_le_of_ne t.2.1 fun h => ht0 (Subtype.ext h.symm)
    have h3 : ε * (ε * t) = t := by rw [← mul_assoc, ← abs_mul_abs_self, hε, one_mul, one_mul]
    rcases ht with ht | ht
    · have h4 : -(ε * t) = 0 := congrArg (fun p => p.1.2.2) ht
      rw [neg_eq_zero.1 h4, mul_zero] at h3
      exact ht1.ne h3
    · have h4 : 0 < ε * -(ε * t) := ht
      linarith
  exact (P.isNonseparating x (U 1) (U (-1)) (hU 1) (hU _) hdisj hcover).elim (hnot 1 (by simp))
    (hnot (-1) (by simp))

end Published2.PolygonPresentationSanity
