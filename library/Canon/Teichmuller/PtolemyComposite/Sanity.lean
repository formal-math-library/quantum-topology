/-
Tests for composites of Ptolemy maps.
-/
import Canon.Teichmuller.PtolemyComposite
import Canon.Teichmuller.IdealArc.Sanity
import Canon.Lemmas.FurtherTheory.PtolemyRepresentation.PuncturedTorus
import Canon.Lemmas.Teichmuller.PtolemyInverse
import Canon.Teichmuller.LambdaLength

/-!
# Tests for composites of Ptolemy maps

* The once punctured torus: two flips send the numbers `p, q, r` to exactly
  `t = (q² + r²) / p`, `(t² + r²) / q` and `r`, so `1, 2, 3` to `13, 89, 3`; a weighting with
  `12` in place of `13` is no composite, nor is a changed weighting of the first triangulation,
  and the composite of the two flips is neither the identity nor a single move.
* A composite of a weighted ideal triangulation is one; a weighting of a family of classes
  that is none has only itself, so it is joined to no weighted triangulation.
* On a punctured surface the composites are the maps of Penner's functor: one map between any two
  triangulations, the identity on each, compatible with composition, given by the exchange
  formula on a flip, and every family with these properties agrees with it.  They are the changes
  of lambda lengths of one decorated metric.
* Mapping classes: carrying numbers along by a homeomorphism and flipping back is a homomorphism
  from the mapping class group, compatible with the composites; a Dehn twist of the torus sends
  `p, q, r` to `p, r, (p² + r²) / q`.  A homeomorphism alone is no composite: `1, 2, 3` is not sent
  to `2, 1, 3`.
-/

noncomputable section

namespace Teichmuller.PtolemyCompositeSanity

open IsotopyClass

variable {S : Type*} [TopologicalSpace S]
  {a b c : Σ τ : Set (IsotopyClass S), τ → {x : ℝ // 0 < x}}

/-- On the once punctured torus a composite takes `1, 2, 3` to numbers with `13` among them. -/
theorem exists_isPtolemyComposite_torus :
    ∃ a b : Σ τ : Set (IsotopyClass Surface.puncturedTorus), τ → {x : ℝ // 0 < x},
      IsPtolemyComposite a b ∧ ∃ c, ∃ hc : c ∈ b.1, (b.2 ⟨c, hc⟩ : ℝ) = 13 :=
  let ⟨a, b, h, _, c, _, hc, he⟩ := IdealArcSanity.exists_isPtolemyMove_torus
  ⟨a, b, Relation.ReflTransGen.single h, c, hc, he⟩

open Surface in
/-- Weights on the classes of the edges of a triangulation of the once punctured torus. -/
def torusWeights (U : IdealTriangulation Surface.puncturedTorus (Fin 2) (Fin 3))
    (w : Fin 3 → {r : ℝ // 0 < r}) :
    Σ τ : Set (IsotopyClass Surface.puncturedTorus), τ → {r : ℝ // 0 < r} :=
  ⟨Set.range fun e => IsotopyClass.mk (U.edgeSet e), fun c => w c.2.choose⟩

open Surface in
/-- Each edge has its weight. -/
theorem torusWeights_apply (U : IdealTriangulation Surface.puncturedTorus (Fin 2) (Fin 3))
    (w : Fin 3 → {r : ℝ // 0 < r}) (e : Fin 3) :
    ((torusWeights U w).2 ⟨_, e, rfl⟩ : ℝ) = w e :=
  congrArg (fun i => (w i : ℝ))
    (IdealArcSanity.injective_mk_edgeSet IdealArcSanity.isPuncturedSurface_torus U
      (Exists.choose_spec (⟨e, rfl⟩ :
        ∃ i, IsotopyClass.mk (U.edgeSet i) = IsotopyClass.mk (U.edgeSet e))))

open Surface in
/-- A flip of the once punctured torus is a move of the weights given by the formula. -/
theorem isPtolemyMove_torusWeights (U : IdealTriangulation Surface.puncturedTorus (Fin 2) (Fin 3))
    {k₁ k₂ : Fin 3} (he : U.side 0 k₁ = U.side 1 k₂) (x y : Fin 3 → {r : ℝ // 0 < r})
    (hother : ∀ e, e ≠ U.side 0 k₁ → (y e : ℝ) = x e)
    (hnew : (y (U.side 0 k₁) : ℝ) = ((x (U.side 0 (k₁ + 1)) : ℝ) * x (U.side 1 (k₂ + 1)) +
      x (U.side 0 (k₁ + 2)) * x (U.side 1 (k₂ + 2))) / x (U.side 0 k₁)) :
    IsPtolemyMove (torusWeights U x)
      (torusWeights (U.diagonalExchange (show (0 : Fin 2) ≠ 1 by decide) he) y) :=
  ⟨Fin 2, Fin 3, U, U.diagonalExchange (by decide : (0 : Fin 2) ≠ 1) he, 0, 1, k₁, k₂,
    fun e => x e, fun e => y e, (by decide : (0 : Fin 2) ≠ 1),
    by convert U.isDiagonalExchange_diagonalExchange (by decide : (0 : Fin 2) ≠ 1) he, rfl, rfl,
    fun e => (dif_pos ⟨e, rfl⟩).trans (torusWeights_apply U x e),
    fun e => (dif_pos ⟨e, rfl⟩).trans (torusWeights_apply _ y e), hother, hnew⟩

open Surface in
/-- **A composite of two moves**: two flips take the weights `1, 2, 3` to `13, 89, 3`, since
`2² + 3² = 13` and `(13² + 3²) / 2 = 89`.  So a composite need be neither the identity, as all
the numbers at the start are at most `3`, nor a single move, as two numbers change. -/
theorem exists_isPtolemyComposite_two_flips :
    ∃ a b : Σ τ : Set (IsotopyClass Surface.puncturedTorus), τ → {x : ℝ // 0 < x},
      IsPtolemyComposite a b ∧ a ≠ b ∧ (∀ c, (a.2 c : ℝ) ≤ 3) ∧
        (∃ c, (b.2 c : ℝ) = 13) ∧ ∃ c, (b.2 c : ℝ) = 89 := by
  let T := IdealTriangulation.puncturedTorus
  have he : T.side 0 0 = T.side 1 1 := rfl
  let T' := T.diagonalExchange (show (0 : Fin 2) ≠ 1 by decide) he
  have he' : T'.side 0 2 = T'.side 1 0 := rfl
  let T'' := T'.diagonalExchange (show (0 : Fin 2) ≠ 1 by decide) he'
  let x : Fin 3 → {r : ℝ // 0 < r} := ![⟨1, one_pos⟩, ⟨2, two_pos⟩, ⟨3, three_pos⟩]
  let y : Fin 3 → {r : ℝ // 0 < r} := ![⟨13, by norm_num⟩, ⟨2, two_pos⟩, ⟨3, three_pos⟩]
  let z : Fin 3 → {r : ℝ // 0 < r} := ![⟨13, by norm_num⟩, ⟨89, by norm_num⟩, ⟨3, three_pos⟩]
  have h₁ : IsPtolemyMove (torusWeights T x) (torusWeights T' y) := by
    refine isPtolemyMove_torusWeights T he x y (fun e h => ?_) ?_
    · change e ≠ 0 at h
      fin_cases e
      · exact absurd rfl h
      all_goals rfl
    · rw [show T.side 0 0 = 0 from rfl, show T.side 0 (0 + 1) = 1 from rfl,
        show T.side 1 (1 + 1) = 1 from rfl, show T.side 0 (0 + 2) = 2 from rfl,
        show T.side 1 (1 + 2) = 2 from rfl]
      simp [x, y]
      norm_num
  have h₂ : IsPtolemyMove (torusWeights T' y) (torusWeights T'' z) := by
    refine isPtolemyMove_torusWeights T' he' y z (fun e h => ?_) ?_
    · rw [show T'.side 0 2 = 1 from rfl] at h
      fin_cases e
      · rfl
      · exact absurd rfl h
      · rfl
    · rw [show T'.side 0 2 = 1 from rfl, show T'.side 0 (2 + 1) = 0 from rfl,
        show T'.side 1 (0 + 1) = 0 from rfl, show T'.side 0 (2 + 2) = 2 from rfl,
        show T'.side 1 (0 + 2) = 2 from rfl]
      simp [y, z]
      norm_num
  have hle : ∀ c, ((torusWeights T x).2 c : ℝ) ≤ 3 := by
    rintro ⟨_, e, rfl⟩
    rw [torusWeights_apply]
    fin_cases e <;> norm_num [x]
  refine ⟨_, _, (Relation.ReflTransGen.single h₁).tail h₂, fun h => ?_, hle,
    ⟨⟨_, 0, rfl⟩, torusWeights_apply T'' z 0⟩, ⟨_, 1, rfl⟩, torusWeights_apply T'' z 1⟩
  have h89 := (h ▸ hle : ∀ c, ((torusWeights T'' z).2 c : ℝ) ≤ 3) ⟨_, 1, rfl⟩
  rw [torusWeights_apply] at h89
  norm_num [z] at h89

open Surface in
/-- The triangulation of the once punctured torus to start from. -/
def torus₀ : IdealTriangulation Surface.puncturedTorus (Fin 2) (Fin 3) :=
  IdealTriangulation.puncturedTorus

open Surface in
/-- Its flip at the edge `0`. -/
def torus₁ : IdealTriangulation Surface.puncturedTorus (Fin 2) (Fin 3) :=
  torus₀.diagonalExchange (show (0 : Fin 2) ≠ 1 by decide)
    (show torus₀.side 0 0 = torus₀.side 1 1 from rfl)

open Surface in
/-- The flip of that at the edge `1`. -/
def torus₂ : IdealTriangulation Surface.puncturedTorus (Fin 2) (Fin 3) :=
  torus₁.diagonalExchange (show (0 : Fin 2) ≠ 1 by decide)
    (show torus₁.side 0 2 = torus₁.side 1 0 from rfl)

/-- The classes of the edges form an ideal triangulation. -/
theorem isIdealTriangulation_torusWeights
    (U : Surface.IdealTriangulation Surface.puncturedTorus (Fin 2) (Fin 3))
    (w : Fin 3 → {r : ℝ // 0 < r}) : IsIdealTriangulation (torusWeights U w).1 :=
  ⟨_, _, U, rfl⟩

/-- **The first flip for all numbers**: it takes `p, q, r` to `(q² + r²) / p, q, r`. -/
theorem isPtolemyMove_torus₁ (x y : Fin 3 → {s : ℝ // 0 < s})
    (h0 : (y 0 : ℝ) = ((x 1 : ℝ) ^ 2 + (x 2 : ℝ) ^ 2) / x 0) (h1 : y 1 = x 1) (h2 : y 2 = x 2) :
    IsPtolemyMove (torusWeights torus₀ x) (torusWeights torus₁ y) := by
  refine isPtolemyMove_torusWeights torus₀ (k₁ := 0) (k₂ := 1) rfl x y (fun e h => ?_) ?_
  · change e ≠ 0 at h
    fin_cases e
    · exact absurd rfl h
    · exact congrArg Subtype.val h1
    · exact congrArg Subtype.val h2
  · change (y 0 : ℝ) = ((x 1 : ℝ) * x 1 + x 2 * x 2) / x 0
    rw [h0]; ring

/-- **The second flip for all numbers**: it takes `t, q, r` to `t, (t² + r²) / q, r`. -/
theorem isPtolemyMove_torus₂ (y z : Fin 3 → {s : ℝ // 0 < s})
    (h1 : (z 1 : ℝ) = ((y 0 : ℝ) ^ 2 + (y 2 : ℝ) ^ 2) / y 1) (h0 : z 0 = y 0) (h2 : z 2 = y 2) :
    IsPtolemyMove (torusWeights torus₁ y) (torusWeights torus₂ z) := by
  refine isPtolemyMove_torusWeights torus₁ (k₁ := 2) (k₂ := 0) rfl y z (fun e h => ?_) ?_
  · change e ≠ 1 at h
    fin_cases e
    · exact congrArg Subtype.val h0
    · exact absurd rfl h
    · exact congrArg Subtype.val h2
  · change (z 1 : ℝ) = ((y 0 : ℝ) * y 0 + y 2 * y 2) / y 1
    rw [h1]; ring

/-- Numbers on one triangulation of the torus that give equal weightings are equal. -/
theorem torusWeights_injective
    (U : Surface.IdealTriangulation Surface.puncturedTorus (Fin 2) (Fin 3))
    {v w : Fin 3 → {r : ℝ // 0 < r}} (h : (torusWeights U v).2 = (torusWeights U w).2) : v = w :=
  funext fun e => Subtype.ext
    ((torusWeights_apply U v e).symm.trans
      ((congrArg Subtype.val (congrFun h ⟨_, e, rfl⟩)).trans (torusWeights_apply U w e)))

/-- **The values are forced, after one flip**: `p, q, r` has exactly the image
`(q² + r²) / p, q, r` on the flipped torus. -/
theorem isPtolemyComposite_torus₁_iff (x w : Fin 3 → {s : ℝ // 0 < s}) :
    IsPtolemyComposite (torusWeights torus₀ x) (torusWeights torus₁ w) ↔
      (w 0 : ℝ) = ((x 1 : ℝ) ^ 2 + (x 2 : ℝ) ^ 2) / x 0 ∧ w 1 = x 1 ∧ w 2 = x 2 := by
  refine ⟨fun h => ?_, fun ⟨h0, h1, h2⟩ =>
    Relation.ReflTransGen.single (isPtolemyMove_torus₁ x w h0 h1 h2)⟩
  let y : Fin 3 → {s : ℝ // 0 < s} :=
    ![⟨((x 1 : ℝ) ^ 2 + (x 2 : ℝ) ^ 2) / x 0,
      div_pos (add_pos (pow_pos (x 1).2 2) (pow_pos (x 2).2 2)) (x 0).2⟩, x 1, x 2]
  have hy : w = y := torusWeights_injective _ <| IdealArcSanity.eq_of_reflTransGen_isPtolemyMove
    IdealArcSanity.isPuncturedSurface_torus (isIdealTriangulation_torusWeights torus₀ x)
    h (.single (isPtolemyMove_torus₁ x y rfl rfl rfl))
  rw [hy]
  exact ⟨rfl, rfl, rfl⟩

/-- **The values are forced, after two flips**: `p, q, r` has exactly the image
`t, (t² + r²) / q, r` with `t = (q² + r²) / p`. -/
theorem isPtolemyComposite_torus₂_iff (x w : Fin 3 → {s : ℝ // 0 < s}) :
    IsPtolemyComposite (torusWeights torus₀ x) (torusWeights torus₂ w) ↔
      (w 0 : ℝ) = ((x 1 : ℝ) ^ 2 + (x 2 : ℝ) ^ 2) / x 0 ∧
        (w 1 : ℝ) = ((w 0 : ℝ) ^ 2 + (x 2 : ℝ) ^ 2) / x 1 ∧ w 2 = x 2 := by
  let t : {s : ℝ // 0 < s} := ⟨((x 1 : ℝ) ^ 2 + (x 2 : ℝ) ^ 2) / x 0,
    div_pos (add_pos (pow_pos (x 1).2 2) (pow_pos (x 2).2 2)) (x 0).2⟩
  let y : Fin 3 → {s : ℝ // 0 < s} := ![t, x 1, x 2]
  let z : Fin 3 → {s : ℝ // 0 < s} := ![t, ⟨((t : ℝ) ^ 2 + (x 2 : ℝ) ^ 2) / x 1,
    div_pos (add_pos (pow_pos t.2 2) (pow_pos (x 2).2 2)) (x 1).2⟩, x 2]
  refine ⟨fun h => ?_, fun ⟨h0, h1, h2⟩ =>
    (Relation.ReflTransGen.single (isPtolemyMove_torus₁ x y rfl rfl rfl)).tail
      (isPtolemyMove_torus₂ y w ?_ (Subtype.ext h0) h2)⟩
  · have hz : w = z := torusWeights_injective _ <| IdealArcSanity.eq_of_reflTransGen_isPtolemyMove
      IdealArcSanity.isPuncturedSurface_torus (isIdealTriangulation_torusWeights torus₀ x)
      h ((Relation.ReflTransGen.single (isPtolemyMove_torus₁ x y rfl rfl rfl)).tail
        (isPtolemyMove_torus₂ y z rfl rfl rfl))
    rw [hz]
    exact ⟨rfl, rfl, rfl⟩
  · change (w 1 : ℝ) = ((t : ℝ) ^ 2 + (x 2 : ℝ) ^ 2) / x 1
    rw [h1, h0]

/-- **The numbers `1, 2, 3` can only become `13, 89, 3`.** -/
theorem isPtolemyComposite_one_two_three_iff (w : Fin 3 → {s : ℝ // 0 < s}) :
    IsPtolemyComposite (torusWeights torus₀ ![⟨1, one_pos⟩, ⟨2, two_pos⟩, ⟨3, three_pos⟩])
        (torusWeights torus₂ w) ↔ (w 0 : ℝ) = 13 ∧ (w 1 : ℝ) = 89 ∧ (w 2 : ℝ) = 3 := by
  let x : Fin 3 → {s : ℝ // 0 < s} := ![⟨1, one_pos⟩, ⟨2, two_pos⟩, ⟨3, three_pos⟩]
  have e0 : (x 0 : ℝ) = 1 := rfl
  have e1 : (x 1 : ℝ) = 2 := rfl
  have e2 : (x 2 : ℝ) = 3 := rfl
  rw [isPtolemyComposite_torus₂_iff, e0, e1, e2]
  constructor
  · rintro ⟨h0, h1, h2⟩
    norm_num at h0
    rw [h0] at h1
    norm_num at h1
    exact ⟨h0, h1, congrArg Subtype.val h2⟩
  · rintro ⟨h0, h1, h2⟩
    exact ⟨by norm_num [h0], by norm_num [h0, h1], Subtype.ext h2⟩

/-- **A failure**: `(2 · 3 + 2 · 3) / 1 = 12`, with the products of adjacent sides, is no value of
a composite. -/
theorem not_isPtolemyComposite_twelve :
    ¬ IsPtolemyComposite (torusWeights torus₀ ![⟨1, one_pos⟩, ⟨2, two_pos⟩, ⟨3, three_pos⟩])
        (torusWeights torus₁ ![⟨12, by norm_num⟩, ⟨2, two_pos⟩, ⟨3, three_pos⟩]) := by
  rw [isPtolemyComposite_torus₁_iff]
  rintro ⟨h, -⟩
  change (12 : ℝ) = ((2 : ℝ) ^ 2 + (3 : ℝ) ^ 2) / 1 at h
  norm_num at h

/-- **A failure**: flips that come back to the triangulation change no number. -/
theorem not_isPtolemyComposite_changed :
    ¬ IsPtolemyComposite (torusWeights torus₀ ![⟨1, one_pos⟩, ⟨2, two_pos⟩, ⟨3, three_pos⟩])
        (torusWeights torus₀ ![⟨2, two_pos⟩, ⟨2, two_pos⟩, ⟨3, three_pos⟩]) := by
  intro h
  have hxy := torusWeights_injective torus₀ <|
    IdealArcSanity.eq_of_reflTransGen_isPtolemyMove IdealArcSanity.isPuncturedSurface_torus
      (isIdealTriangulation_torusWeights torus₀ ![⟨1, one_pos⟩, ⟨2, two_pos⟩, ⟨3, three_pos⟩])
      (y := (torusWeights torus₀ ![⟨2, two_pos⟩, ⟨2, two_pos⟩, ⟨3, three_pos⟩]).2)
      (y' := (torusWeights torus₀ ![⟨1, one_pos⟩, ⟨2, two_pos⟩, ⟨3, three_pos⟩]).2) h .refl
  have := congrArg Subtype.val (congrFun hxy 0)
  norm_num at this

/-- A move starts and ends at ideal triangulations. -/
theorem isIdealTriangulation_of_isPtolemyMove (h : IsPtolemyMove a b) :
    IsIdealTriangulation a.1 ∧ IsIdealTriangulation b.1 := by
  obtain ⟨F, E, T, T', f₁, f₂, k₁, k₂, x, y, -, -, ha, hb, -⟩ := h
  exact ⟨⟨F, E, T, ha⟩, F, E, T', hb⟩

/-- **The source's domain is closed**: composites of weighted ideal triangulations are ones. -/
theorem isIdealTriangulation_of_isPtolemyComposite {S : Type} [TopologicalSpace S]
    (a b : Σ τ : Set (IsotopyClass S), τ → {x : ℝ // 0 < x}) (h : IsPtolemyComposite a b)
    (ha : IsIdealTriangulation a.1) : IsIdealTriangulation b.1 :=
  (Relation.ReflTransGen.cases_tail h).elim (fun e => e ▸ ha)
    fun ⟨_, _, hm⟩ => (isIdealTriangulation_of_isPtolemyMove hm).2

/-- **Outside the domain the default is the identity alone.** -/
theorem eq_of_not_isIdealTriangulation {S : Type} [TopologicalSpace S]
    (a b : Σ τ : Set (IsotopyClass S), τ → {x : ℝ // 0 < x}) (h : IsPtolemyComposite a b)
    (ha : ¬ IsIdealTriangulation a.1) : a = b := by
  rcases Relation.ReflTransGen.cases_head h with h | ⟨c, hm, -⟩
  · exact h
  · exact absurd (isIdealTriangulation_of_isPtolemyMove hm).1 ha

/-- The empty family of classes is no ideal triangulation of the torus. -/
theorem not_isIdealTriangulation_empty :
    ¬ IsIdealTriangulation (∅ : Set (IsotopyClass Surface.puncturedTorus)) := by
  rintro ⟨F, E, T, hT⟩
  obtain ⟨e⟩ : Nonempty E := by
    obtain ⟨q⟩ : Nonempty Surface.puncturedTorus :=
      ⟨torus₀.faceMap 0 ⟨fun _ => 1 / 3, ⟨fun _ => by norm_num, by simp⟩, fun _ => by norm_num⟩⟩
    obtain ⟨⟨f, -⟩, -⟩ := Quot.exists_rep (T.toHomeomorph.symm q)
    exact ⟨T.side f 0⟩
  exact hT.symm.le ⟨e, rfl⟩

/-- **A failure**: on the torus the empty family of classes is joined to no weighted
triangulation. -/
theorem not_isPtolemyComposite_empty :
    ¬ IsPtolemyComposite ⟨∅, fun c => c.2.elim⟩
        (torusWeights torus₀ ![⟨1, one_pos⟩, ⟨2, two_pos⟩, ⟨3, three_pos⟩]) := by
  intro h
  have he := congrArg Sigma.fst
    (eq_of_not_isIdealTriangulation _ _ h not_isIdealTriangulation_empty)
  have ht := isIdealTriangulation_torusWeights torus₀ ![⟨1, one_pos⟩, ⟨2, two_pos⟩, ⟨3, three_pos⟩]
  rw [← he] at ht
  exact not_isIdealTriangulation_empty ht

/-- The empty sequence gives the identity. -/
theorem isPtolemyComposite_refl {S : Type} [TopologicalSpace S]
    (a : Σ τ : Set (IsotopyClass S), τ → {x : ℝ // 0 < x}) : IsPtolemyComposite a a :=
  Relation.ReflTransGen.refl

/-- A move is a composite. -/
theorem isPtolemyComposite_of_isPtolemyMove (h : IsPtolemyMove a b) : IsPtolemyComposite a b :=
  Relation.ReflTransGen.single h

/-- Composites compose. -/
theorem isPtolemyComposite_trans (h : IsPtolemyComposite a b) (h' : IsPtolemyComposite b c) :
    IsPtolemyComposite a c :=
  Relation.ReflTransGen.trans h h'

/-- The flips taken backwards invert a composite. -/
theorem isPtolemyComposite_symm (h : IsPtolemyComposite a b) : IsPtolemyComposite b a := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ h ih => exact (Relation.ReflTransGen.single h.symm).trans ih

/-- A composite other than the identity begins with a move. -/
theorem eq_or_exists_isPtolemyMove {S : Type} [TopologicalSpace S]
    (a b : Σ τ : Set (IsotopyClass S), τ → {x : ℝ // 0 < x}) (h : IsPtolemyComposite a b) :
    a = b ∨ ∃ c, IsPtolemyMove a c := by
  rcases Relation.ReflTransGen.cases_head h with h | ⟨c, h, -⟩
  · exact Or.inl h
  · exact Or.inr ⟨c, h⟩

/-- On a punctured surface two composites with one source and target triangulation agree. -/
theorem eq_of_isPtolemyComposite {Sbar : Type*} [TopologicalSpace Sbar] {ι : S → Sbar} {g n : ℕ}
    (hS : Surface.IsPuncturedSurface ι g n) {σ τ : Set (IsotopyClass S)}
    (hσ : IsIdealTriangulation σ) {x : σ → {r : ℝ // 0 < r}} {y y' : τ → {r : ℝ // 0 < r}}
    (h : IsPtolemyComposite ⟨σ, x⟩ ⟨τ, y⟩) (h' : IsPtolemyComposite ⟨σ, x⟩ ⟨τ, y'⟩) : y = y' :=
  IdealArcSanity.eq_of_reflTransGen_isPtolemyMove hS hσ h h'

/-- Lambda lengths obey Ptolemy's relation on a punctured surface. -/
theorem hasPtolemyRelation {Sbar : Type*} [TopologicalSpace Sbar] {ι : S → Sbar} {g n : ℕ}
    (hS : Surface.IsPuncturedSurface ι g n) : DecoratedSpace.HasPtolemyRelation ι :=
  fun _ _ _ T T' _ _ _ _ hne hex p =>
    DecoratedSpace.ptolemy_of_isDiagonalExchange hS T T' hne hex p

/-- **The source's functor**: on a punctured surface there is one map between the numbers on any
two ideal triangulations, whose graph the composites are; it is the identity on each
triangulation, respects composition and is the exchange formula on each flip. -/
theorem exists_functor_isPtolemyComposite {Sbar : Type*} [TopologicalSpace Sbar] {ι : S → Sbar}
    {g n : ℕ} (hS : Surface.IsPuncturedSurface ι g n) :
    ∃ Θ : ∀ σ τ : Set (IsotopyClass S), (σ → {r : ℝ // 0 < r}) → τ → {r : ℝ // 0 < r},
      (∀ σ τ, IsIdealTriangulation σ → IsIdealTriangulation τ → ∀ x y,
        IsPtolemyComposite ⟨σ, x⟩ ⟨τ, y⟩ ↔ y = Θ σ τ x) ∧
      (∀ σ, IsIdealTriangulation σ → ∀ x, Θ σ σ x = x) ∧
      (∀ σ τ υ, IsIdealTriangulation σ → IsIdealTriangulation τ → IsIdealTriangulation υ →
        ∀ x, Θ τ υ (Θ σ τ x) = Θ σ υ x) ∧
      ∀ a b, IsPtolemyMove a b → b.2 = Θ a.1 b.1 a.2 := by
  have hcoord : DecoratedSpace.HasLambdaCoordinates ι := fun F E T => by
    obtain ⟨hfin, -, -, Φ, hΦ⟩ := Teichmuller.exists_homeomorph_lambdaLength hS T
    refine ⟨hfin, ?_⟩
    convert Φ.bijective using 1
    exact funext fun h => funext fun e => Subtype.ext (hΦ h e).symm
  obtain ⟨Θ, -, hΘ, -⟩ :=
    DecoratedSpace.exists_changeMap_mappingClassMap hS hcoord (hasPtolemyRelation hS)
  refine ⟨Θ, hΘ,
    fun σ hσ x => ((hΘ σ σ hσ hσ x x).1 .refl).symm, fun σ τ υ hσ hτ hυ x => ?_, fun a b h => ?_⟩
  · exact (hΘ σ υ hσ hυ x _).1 (((hΘ σ τ hσ hτ x _).2 rfl).trans ((hΘ τ υ hτ hυ _ _).2 rfl))
  · obtain ⟨ha, hb⟩ := isIdealTriangulation_of_isPtolemyMove h
    exact (hΘ a.1 b.1 ha hb a.2 b.2).1 (.single h)

/-- **The notion back**: any family of maps which is the identity on each triangulation, respects
composition and is the exchange formula on each flip has the composites for its graph; so it
agrees on all triangulations with every other one. -/
theorem isPtolemyComposite_iff_of_functor {Sbar : Type*} [TopologicalSpace Sbar] {ι : S → Sbar}
    {g n : ℕ} (hS : Surface.IsPuncturedSurface ι g n)
    (G : ∀ σ τ : Set (IsotopyClass S), (σ → {r : ℝ // 0 < r}) → τ → {r : ℝ // 0 < r})
    (hid : ∀ σ, IsIdealTriangulation σ → ∀ x, G σ σ x = x)
    (hcomp : ∀ σ τ υ, IsIdealTriangulation σ → IsIdealTriangulation τ → IsIdealTriangulation υ →
      ∀ x, G τ υ (G σ τ x) = G σ υ x)
    (hflip : ∀ a b, IsPtolemyMove a b → b.2 = G a.1 b.1 a.2)
    {σ τ : Set (IsotopyClass S)} (hσ : IsIdealTriangulation σ) (hτ : IsIdealTriangulation τ)
    (x : σ → {r : ℝ // 0 < r}) (y : τ → {r : ℝ // 0 < r}) :
    IsPtolemyComposite ⟨σ, x⟩ ⟨τ, y⟩ ↔ y = G σ τ x := by
  have key : ∀ b, Relation.ReflTransGen IsPtolemyMove ⟨σ, x⟩ b →
      IsIdealTriangulation b.1 ∧ b.2 = G σ b.1 x := by
    intro b h
    induction h with
    | refl => exact ⟨hσ, (hid σ hσ x).symm⟩
    | tail _ hm ih =>
      obtain ⟨hc, hd⟩ := isIdealTriangulation_of_isPtolemyMove hm
      exact ⟨hd, (hflip _ _ hm).trans (by rw [ih.2]; exact hcomp _ _ _ hσ hc hd x)⟩
  obtain ⟨Θ, hΘ, -⟩ := exists_functor_isPtolemyComposite hS
  refine ⟨fun h => (key _ h).2, fun h => ?_⟩
  have hc := (hΘ σ τ hσ hτ x (Θ σ τ x)).2 rfl
  rwa [h, ← (key _ hc).2]

/-- **Lambda lengths**: composites send the lambda lengths of a decorated metric on one
triangulation to exactly those of the same metric on the other, whatever the two triangulations. -/
theorem isPtolemyComposite_lambdaLength_iff {Sbar : Type*} [TopologicalSpace Sbar] {ι : S → Sbar}
    {g n : ℕ} (hS : Surface.IsPuncturedSurface ι g n) {σ τ : Set (IsotopyClass S)}
    (hσ : IsIdealTriangulation σ) (hτ : IsIdealTriangulation τ) (p : DecoratedSpace ι)
    (x : σ → {r : ℝ // 0 < r}) (hx : ∀ A (hA : IsotopyClass.mk A ∈ σ),
      (x ⟨_, hA⟩ : ℝ) = DecoratedSpace.lambdaLength p A)
    (y : τ → {r : ℝ // 0 < r}) :
    IsPtolemyComposite ⟨σ, x⟩ ⟨τ, y⟩ ↔
      ∀ A (hA : IsotopyClass.mk A ∈ τ), (y ⟨_, hA⟩ : ℝ) = DecoratedSpace.lambdaLength p A := by
  have hval : ∀ {υ : Set (IsotopyClass S)} (z : υ → {r : ℝ // 0 < r}),
      (∀ A (hA : IsotopyClass.mk A ∈ υ), (z ⟨_, hA⟩ : ℝ) = DecoratedSpace.lambdaLength p A) ↔
        z = DecoratedSpace.lambdaCoord υ p := by
    refine fun {υ} z => ⟨fun h => funext fun c => ?_, fun h A hA => ?_⟩
    · obtain ⟨c, hc⟩ := c
      obtain ⟨A, rfl⟩ := Quot.exists_rep c
      exact Subtype.ext ((h A hc).trans (DecoratedSpace.coe_lambdaCoord hS υ p hc).symm)
    · rw [h]
      exact DecoratedSpace.coe_lambdaCoord hS υ p hA
  obtain rfl := (hval x).1 hx
  rw [hval y, ← DecoratedSpace.reflTransGen_isPtolemyMove_iff hS (hasPtolemyRelation hS) hσ hτ p y]
  rfl

/-! ### Mapping classes -/

/-- **A failure**: exchanging the first two numbers, as the reflection of the torus in its diagonal
does, is no composite of flips. -/
theorem not_isPtolemyComposite_exchanged :
    ¬ IsPtolemyComposite (torusWeights torus₀ ![⟨1, one_pos⟩, ⟨2, two_pos⟩, ⟨3, three_pos⟩])
        (torusWeights torus₀ ![⟨2, two_pos⟩, ⟨1, one_pos⟩, ⟨3, three_pos⟩]) := by
  intro h
  have hxy := torusWeights_injective torus₀ <|
    IdealArcSanity.eq_of_reflTransGen_isPtolemyMove IdealArcSanity.isPuncturedSurface_torus
      (isIdealTriangulation_torusWeights torus₀ ![⟨1, one_pos⟩, ⟨2, two_pos⟩, ⟨3, three_pos⟩])
      (y := (torusWeights torus₀ ![⟨2, two_pos⟩, ⟨1, one_pos⟩, ⟨3, three_pos⟩]).2)
      (y' := (torusWeights torus₀ ![⟨1, one_pos⟩, ⟨2, two_pos⟩, ⟨3, three_pos⟩]).2) h .refl
  have := congrArg Subtype.val (congrFun hxy 0)
  norm_num at this

open FurtherTheory.PtolemyRepresentation in
/-- **Homeomorphisms carry composites to composites**, the image of a class bearing the number of
the class. -/
theorem isPtolemyComposite_image (m : S ≃ₜ S) (h : IsPtolemyComposite a b) :
    IsPtolemyComposite (mapWeights m a) (mapWeights m b) :=
  isPtolemyComposite_mapWeights h m

open FurtherTheory.PtolemyRepresentation in
/-- **The mapping class group acts on the numbers**: there is exactly one homomorphism to the
permutations of the numbers on an ideal triangulation under which a homeomorphism carries numbers
to the image triangulation and composites carry them back. -/
theorem existsUnique_mappingClassGroup_hom {Sbar : Type*} [TopologicalSpace Sbar] {ι : S → Sbar}
    {g n : ℕ} (hS : Surface.IsPuncturedSurface ι g n) {τ : Set (IsotopyClass S)}
    (hτ : IsIdealTriangulation τ) :
    ∃! r : Homeomorph.MappingClassGroup S →* Equiv.Perm (τ → {x : ℝ // 0 < x}),
      ∀ (m : S ≃ₜ S) (x y : τ → {x : ℝ // 0 < x}),
        IsPtolemyComposite (mapWeights m ⟨τ, x⟩) ⟨τ, y⟩ ↔
          r (Homeomorph.MappingClassGroup.mk m) x = y :=
  existsUnique_monoidHom hS hτ

open FurtherTheory.PtolemyRepresentation in
/-- The actions on the numbers of two triangulations commute with the composites. -/
theorem exists_mappingClassGroup_hom_natural {Sbar : Type*} [TopologicalSpace Sbar] {ι : S → Sbar}
    {g n : ℕ} (hS : Surface.IsPuncturedSurface ι g n) :
    ∃ r : ∀ τ : {τ : Set (IsotopyClass S) // IsIdealTriangulation τ},
        Homeomorph.MappingClassGroup S →* Equiv.Perm (τ.1 → {x : ℝ // 0 < x}),
      (∀ τ (m : S ≃ₜ S) x y, IsPtolemyComposite (mapWeights m ⟨τ.1, x⟩) ⟨τ.1, y⟩ ↔
        r τ (Homeomorph.MappingClassGroup.mk m) x = y) ∧
      ∀ σ τ a x y, IsPtolemyComposite ⟨σ.1, x⟩ ⟨τ.1, y⟩ →
        IsPtolemyComposite ⟨σ.1, r σ a x⟩ ⟨τ.1, r τ a y⟩ :=
  exists_monoidHom_natural hS

open FurtherTheory.PtolemyRepresentation in
/-- **A Dehn twist in numbers**: on the once punctured torus the twist `(z, w) ↦ (z / w, w)`,
followed by the flips that lead back to the triangulation, sends `p, q, r` to exactly
`p, r, (p² + r²) / q`. -/
theorem isPtolemyComposite_dehnTwist_iff (x y : Fin 3 → {r : ℝ // 0 < r}) :
    IsPtolemyComposite (mapWeights torusTwist (listWeights torusArc x)) (listWeights torusArc y) ↔
      y 0 = x 0 ∧ y 1 = x 2 ∧ (y 2 : ℝ) = ((x 0 : ℝ) ^ 2 + (x 2 : ℝ) ^ 2) / x 1 :=
  isPtolemyComposite_torusTwist_iff x y

open FurtherTheory.PtolemyRepresentation in
/-- Its powers take `1, 1, 1` to `1` and two Fibonacci numbers, so they are all different. -/
theorem dehnTwist_pow {r : Homeomorph.MappingClassGroup Surface.puncturedTorus →*
      Equiv.Perm (Set.range torusArc → {x : ℝ // 0 < x})}
    (hr : ∀ (m : Surface.puncturedTorus ≃ₜ Surface.puncturedTorus) x y,
      IsPtolemyComposite (mapWeights m ⟨Set.range torusArc, x⟩) ⟨Set.range torusArc, y⟩ ↔
        r (Homeomorph.MappingClassGroup.mk m) x = y) (n : ℕ) :
    r (Homeomorph.MappingClassGroup.mk torusTwist ^ (n + 1)) (torusNumbers fun _ => ⟨1, one_pos⟩) =
      torusNumbers ![⟨1, one_pos⟩, oddFib n, oddFib (n + 1)] :=
  torusTwist_pow hr n

end Teichmuller.PtolemyCompositeSanity

end
