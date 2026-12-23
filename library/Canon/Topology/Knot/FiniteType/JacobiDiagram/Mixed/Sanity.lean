import Canon.Topology.Knot.FiniteType.JacobiDiagram.Mixed
import Canon.Lemmas.JacobiDiagram.ClosedCount

noncomputable section

open JacobiDiagram (HalfEdge)

local notation "𝕎" => TangleSkeleton.withCircles (TangleSkeleton.twist 0) 1

namespace JacobiDiagram.MixedSanity

variable {X : TangleSkeleton} {Y : Type*}

/-- The chord (strut, hair) joining two distinct univalent half-edges `a`, `b`. -/
def chord [DecidableEq Y] (a b : HalfEdge X Y) (hab : a ≠ b) (ha : a.isInner = false)
    (hb : b.isInner = false) : JacobiDiagram X Y where
  ends := {a, b}
  pair e := if e = a then b else if e = b then a else e
  pair_pair e := by
    have hba := hab.symm
    by_cases h1 : e = a <;> by_cases h2 : e = b <;> simp_all
  pair_eq_self e := by
    have hba := hab.symm
    by_cases h1 : e = a <;> by_cases h2 : e = b <;> simp_all
  inner_mem v k k' h := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with rfl | rfl <;> simp [HalfEdge.isInner] at ha hb

/-- A chord is boundary connected. -/
theorem chord_isBC [DecidableEq Y] {a b : HalfEdge X Y} {hab ha hb} :
    (chord a b hab ha hb).IsBoundaryConnected := fun e he => ⟨e, by
  simp only [chord, Finset.mem_insert, Finset.mem_singleton] at he
  rcases he with rfl | rfl <;> assumption, .refl⟩

/-- A diagram is determined by its pairing. -/
theorem ext_of_pair {D D' : JacobiDiagram X Y} (h : ∀ e, D.pair e = D'.pair e) : D = D' :=
  JacobiDiagram.ext (Finset.ext fun e => by
    rw [← not_iff_not, ← D.pair_eq_self, ← D'.pair_eq_self, h]) (funext h)

/-- The empty diagram. -/
def emptyDiagram : JacobiDiagram X Y where
  ends := ∅
  pair e := e
  pair_pair _ := rfl
  pair_eq_self e := iff_of_true rfl (Finset.notMem_empty e)
  inner_mem _ _ _ h := absurd h (Finset.notMem_empty _)

/-- The empty diagram is boundary connected. -/
theorem emptyDiagram_isBC : (emptyDiagram : JacobiDiagram X Y).IsBoundaryConnected :=
  fun e he => absurd he (Finset.notMem_empty e)

/-- The vacuum theta graph (trivalent vertices `0`, `1`, slot `k` joined to slot `k`). -/
def theta [DecidableEq Y] : JacobiDiagram X Y where
  ends := (Finset.range 2 ×ˢ Finset.univ).image fun p : ℕ × Fin 3 => .inner p.1 p.2
  pair
    | .inner v k => if v < 2 then .inner (1 - v) k else .inner v k
    | e => e
  pair_pair := by
    rintro (⟨v, k⟩ | _ | _)
    · by_cases h : v < 2
      · simp [h, show 1 - v < 2 by omega, show 1 - (1 - v) = v by omega]
      · simp [h]
    · rfl
    · rfl
  pair_eq_self := by
    rintro (⟨v, k⟩ | _ | _)
    · by_cases h : v < 2 <;> simp [h] <;> omega
    · simp
    · simp
  inner_mem v k k' h := by
    simp only [Finset.mem_image, Finset.mem_product, Finset.mem_range, Finset.mem_univ,
      and_true, Prod.exists, HalfEdge.inner.injEq] at h ⊢
    obtain ⟨a, b, ha, rfl, -⟩ := h
    exact ⟨a, k', ha, rfl, rfl⟩

/-- Only trivalent half-edges are reachable in the theta graph. -/
theorem theta_not_isBC [DecidableEq Y] : ¬ (theta : JacobiDiagram X Y).IsBoundaryConnected := by
  intro h
  obtain ⟨e', he', hr⟩ := h (.inner 0 0) (by simp [theta])
  suffices e'.isInner = true by simp [this] at he'
  induction hr with
  | refl => rfl
  | @tail b c _ hbc ih =>
    rcases hbc with rfl | ⟨v, k, k', -, rfl⟩
    · rcases b with ⟨v, k⟩ | _ | _
      · show (if v < 2 then HalfEdge.inner (1 - v) k else .inner v k).isInner = true
        split_ifs <;> rfl
      · simp [HalfEdge.isInner] at ih
      · simp [HalfEdge.isInner] at ih
    · rfl

/-- A diagram is empty exactly when its pairing is the identity. -/
theorem ends_eq_empty_iff (D : JacobiDiagram X Y) : D.ends = ∅ ↔ ∀ e, D.pair e = e := by
  simp only [Finset.eq_empty_iff_forall_notMem, D.pair_eq_self]

/-- Renaming keeps emptiness. -/
theorem ends_eq_empty_iff_of_relabel {σ : Equiv.Perm (HalfEdge X Y)} {D D' : JacobiDiagram X Y}
    (h : IsRelabel σ D D') : D.ends = ∅ ↔ D'.ends = ∅ := by
  rw [ends_eq_empty_iff, ends_eq_empty_iff]
  refine ⟨fun hD x => ?_, fun hD' e => σ.injective (by rw [← h e, hD'])⟩
  obtain ⟨e, rfl⟩ := σ.surjective x
  rw [h e, hD]

/-- A renaming maps the diagram onto the renamed one. -/
theorem mem_of_relabel {σ : Equiv.Perm (HalfEdge X Y)} {D D' : JacobiDiagram X Y}
    (h : IsRelabel σ D D') (e : HalfEdge X Y) : σ e ∈ D'.ends ↔ e ∈ D.ends := by
  rw [← not_iff_not, ← D'.pair_eq_self, ← D.pair_eq_self, h, σ.apply_eq_iff_eq]

/-- A diagram with a moved half-edge is not empty. -/
theorem ends_ne_empty {D : JacobiDiagram X Y} {e : HalfEdge X Y} (h : D.pair e ≠ e) :
    D.ends ≠ ∅ := fun h' => h ((ends_eq_empty_iff D).1 h' e)

open Classical in
/-- The coefficient of the empty diagram. -/
def emptyCoeff (R : Type*) [CommRing R] : (JacobiDiagram X Y →₀ R) →ₗ[R] R :=
  Finsupp.linearCombination R fun D => if D.ends = ∅ then 1 else 0

open Classical in
/-- `emptyCoeff` on a basis vector. -/
theorem emptyCoeff_single (R : Type*) [CommRing R] (D : JacobiDiagram X Y) :
    emptyCoeff R (.single D 1) = if D.ends = ∅ then 1 else 0 := by
  simp [emptyCoeff]

/-- `emptyCoeff` kills renaming, AS, IHX and STU relators. -/
theorem emptyCoeff_relator {R : Type*} [CommRing R] {b : Bool} {r : JacobiDiagram X Y →₀ R}
    (h : Relator R b r) : emptyCoeff R r = 0 := by
  cases h with
  | @iso D D' h =>
    obtain ⟨σ, hσ, -⟩ := h
    have := ends_eq_empty_iff_of_relabel hσ
    by_cases hD : D.ends = ∅
    · simp [emptyCoeff_single, hD, this.1 hD]
    · simp [emptyCoeff_single, hD, mt this.2 hD]
  | @as D D' _ h =>
    obtain ⟨v, hv, hσ⟩ := h
    have h1 : D.ends ≠ ∅ := Finset.ne_empty_of_mem hv
    have h2 : D'.ends ≠ ∅ := mt (ends_eq_empty_iff_of_relabel hσ).2 h1
    simp only [map_add, emptyCoeff_single, h1, h2, if_false, add_zero]
  | @ihx D₁ D₂ D₃ _ h =>
    obtain ⟨u, w, huw, hp, h12, h23⟩ := h
    have h1 : D₁.ends ≠ ∅ := ends_ne_empty (e := .inner u 0) (by rw [hp]; simp [Ne.symm huw])
    have h2 : D₂.ends ≠ ∅ := mt (ends_eq_empty_iff_of_relabel h12).2 h1
    have h3 : D₃.ends ≠ ∅ := mt (ends_eq_empty_iff_of_relabel h23).2 h2
    simp only [map_add, emptyCoeff_single, h1, h2, h3, if_false, add_zero]
  | @stu S T U h =>
    obtain ⟨v, j, t, t', -, hp, -, hTU, -⟩ := h
    have h1 : S.ends ≠ ∅ := ends_ne_empty (e := .inner v 0) (by rw [hp]; simp)
    have := ends_eq_empty_iff_of_relabel hTU
    by_cases hT : T.ends = ∅
    · simp [emptyCoeff_single, h1, hT, this.1 hT]
    · simp [emptyCoeff_single, h1, hT, mt this.2 hT]

/-- A tangle diagram on a skeleton without components is empty. -/
theorem ends_eq_empty_of_noComponents (hX : Fin X.circles ⊕ Fin X.arcs → False)
    (D : TangleJacobiDiagram X) : D.1.ends = ∅ :=
  Finset.eq_empty_of_forall_notMem fun e he => by
    obtain ⟨e', hi, -⟩ := D.2 e he
    rcases e' with _ | ⟨y, _⟩ | ⟨j, _⟩
    · simp [HalfEdge.isInner] at hi
    · exact y.elim
    · exact hX j

/-- The chord with feet at positions `0`, `1` of the component `j`. -/
abbrev footChord [DecidableEq Y] (j : Fin X.circles ⊕ Fin X.arcs) : JacobiDiagram X Y :=
  chord (.foot j 0) (.foot j 1) (by simp) rfl rfl

/-- The feet of `footChord j` are at positions `0` and `1`. -/
theorem mem_footChord [DecidableEq Y] {j j' : Fin X.circles ⊕ Fin X.arcs} {t : ℕ}
    (h : HalfEdge.foot j' t ∈ (footChord j : JacobiDiagram X Y).ends) : t = 0 ∨ t = 1 := by
  simp only [footChord, chord, Finset.mem_insert, Finset.mem_singleton,
    HalfEdge.foot.injEq] at h
  rcases h with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> simp

/-- The strut with both legs labelled `some ()`. -/
abbrev someStrut : JacobiDiagram X (Option Unit) :=
  chord (.leg (some ()) 0) (.leg (some ()) 1) (by simp) rfl rfl

/-- The strut with both legs labelled `()`. -/
abbrev unitStrut : JacobiDiagram X Unit :=
  chord (.leg () 0) (.leg () 1) (by simp) rfl rfl

/-- On one circle the tangle diagrams are the closed diagrams of knots. A carrier that
drops boundary connectedness, or allows legs, fails.
Catalogue: qt-def-jacobi-diagram-with-a-tangle-skeleton. -/
theorem tangleJacobiDiagram_circle : TangleJacobiDiagram 𝕎 = NamedChineseCharacterDiagram := by
  rfl

/-- Non-instance: the vacuum theta graph is not a tangle diagram (every component must meet `X`).
Catalogue: qt-def-jacobi-diagram-with-a-tangle-skeleton. -/
theorem tangleJacobiDiagram_ne_theta (D : TangleJacobiDiagram X) : D.1 ≠ theta :=
  fun h => theta_not_isBC (h ▸ D.2)

/-- On one strand the chord with feet at the positions `0, 1` is isomorphic to the chord with feet
at the positions `0, 2`: the swap of the positions `1, 2` keeps the order of the two feet. -/
theorem isIso_chord_shift :
    IsIso (X := .twist 1) (Y := Empty) (footChord (.inr ⟨0, by decide⟩))
      (chord (.foot (.inr ⟨0, by decide⟩) 0) (.foot (.inr ⟨0, by decide⟩) 2) (by simp) rfl rfl) := by
  refine ⟨Equiv.swap (.foot (.inr ⟨0, by decide⟩) 1) (.foot (.inr ⟨0, by decide⟩) 2),
    fun e => ?_, fun v => ⟨v, 0, fun k => ?_⟩, fun y => y.elim, fun _ => Equiv.swap 1 2,
    fun j t => ?_, fun a s t hs ht hst => ?_, fun j s t u hs ht hu hst htu => ?_⟩
  · simp only [footChord, chord, Equiv.swap_apply_def]
    split_ifs <;> simp_all
  · rw [add_zero]; exact Equiv.swap_apply_of_ne_of_ne (by simp) (by simp)
  · have hj : j = .inr ⟨0, by decide⟩ := by
      rcases j with i | i
      · exact i.elim0
      · have := i.2; change i.val < 1 at this
        exact congrArg Sum.inr (Fin.ext (by show i.val = 0; omega))
    subst hj
    beta_reduce
    rcases eq_or_ne t 1 with rfl | h1
    · simp
    rcases eq_or_ne t 2 with rfl | h2
    · simp
    rw [Equiv.swap_apply_of_ne_of_ne (by simpa using h1) (by simpa using h2),
      Equiv.swap_apply_of_ne_of_ne h1 h2]
  · rcases mem_footChord hs with rfl | rfl <;> rcases mem_footChord ht with rfl | rfl <;>
      simp_all [Equiv.swap_apply_def]
  · rcases mem_footChord hs with rfl | rfl <;> rcases mem_footChord ht with rfl | rfl <;>
      rcases mem_footChord hu with rfl | rfl <;> omega

/-- On one circle `C(X)` is the space `C` of closed diagrams of knots. A quotient by the
wrong relations (none, or not STU) fails.
Catalogue: qt-def-space-of-closed-jacobi-diagrams-with-skeleton-x. -/
theorem tangleJacobiSpace_circle (R : Type*) [CommRing R] :
    TangleJacobiSpace R 𝕎 = ClosedJacobiSpace R := by
  rfl

/-- Nondegenerate: the empty diagram is a nonzero element of `C(X)` over `ℚ`. A quotient by
relations that kill everything fails.
Catalogue: qt-def-space-of-closed-jacobi-diagrams-with-skeleton-x. -/
theorem tangleJacobiSpace_mk_empty_ne_zero :
    (Submodule.Quotient.mk (Finsupp.single (⟨emptyDiagram, emptyDiagram_isBC⟩ :
      TangleJacobiDiagram X) (1 : ℚ)) : TangleJacobiSpace ℚ X) ≠ 0 := by
  rw [Ne, Submodule.Quotient.mk_eq_zero]
  intro h
  have h2 := (Submodule.span_le (p := LinearMap.ker
    ((emptyCoeff ℚ).comp (Finsupp.lmapDomain ℚ ℚ Subtype.val)))).2
    (fun r hr => LinearMap.mem_ker.2 (emptyCoeff_relator hr)) h
  simp [emptyCoeff_single, emptyDiagram, Finsupp.lmapDomain_apply,
    Finsupp.mapDomain_single] at h2

/-- Degenerate: `Cₙ(∅) = 0` for `n > 0` (a tangle diagram on the empty skeleton is empty). A
filtration (degree at most `n`) in place of the grading fails.
Catalogue: qt-def-space-of-closed-jacobi-diagrams-with-skeleton-x. -/
theorem gradedPart_empty (R : Type*) [CommRing R] {n : ℕ} (hn : 0 < n) :
    TangleJacobiSpace.gradedPart R (.twist 0) n = ⊥ := by
  rw [TangleJacobiSpace.gradedPart, Submodule.span_eq_bot]
  rintro _ ⟨⟨D, hD⟩, rfl⟩
  have hE := ends_eq_empty_of_noComponents (fun j => j.elim Fin.elim0 Fin.elim0) D
  simp [JacobiDiagram.degree, hE] at hD
  omega

open Classical in
/-- `emptyCoeff` on `C(X)`, the coefficient of the empty diagram. -/
def tangleEmptyCoeff : TangleJacobiSpace ℚ X →ₗ[ℚ] ℚ :=
  Submodule.liftQ _ ((emptyCoeff ℚ).comp (Finsupp.lmapDomain ℚ ℚ Subtype.val)) <|
    Submodule.span_le.2 fun _ hr => LinearMap.mem_ker.2 (emptyCoeff_relator hr)

/-- Nondegenerate: on one circle there is a nonzero weight system of degree `0` (the coefficient
of the empty diagram, which spans `C₀`). A space of weight systems with one element fails.
Catalogue: qt-def-weight-system-of-a-tangle-invariant. -/
theorem tangleWeightSystem_nontrivial : Nontrivial (TangleWeightSystem ℚ 𝕎 0) := by
  have hmem : (Submodule.Quotient.mk (Finsupp.single (⟨emptyDiagram, emptyDiagram_isBC⟩ :
      TangleJacobiDiagram 𝕎) (1 : ℚ)) : TangleJacobiSpace ℚ 𝕎) ∈
      TangleJacobiSpace.gradedPart ℚ 𝕎 0 :=
    Submodule.subset_span ⟨⟨⟨emptyDiagram, emptyDiagram_isBC⟩, by
      simp [JacobiDiagram.degree, emptyDiagram]⟩, rfl⟩
  refine ⟨⟨tangleEmptyCoeff.domRestrict _, 0, fun h => ?_⟩⟩
  have := LinearMap.congr_fun h ⟨_, hmem⟩
  simp [tangleEmptyCoeff, emptyCoeff_single, emptyDiagram, Finsupp.lmapDomain_apply,
    Finsupp.mapDomain_single] at this

/-- Degenerate: on the empty skeleton the only weight system of degree `n > 0` is `0`. A weight
system defined on all of `C(X)` (not on `Cₙ(X)`) fails.
Catalogue: qt-def-weight-system-of-a-tangle-invariant. -/
theorem tangleWeightSystem_empty (R : Type*) [CommRing R] {n : ℕ} (hn : 0 < n) :
    Subsingleton (TangleWeightSystem R (.twist 0) n) :=
  ⟨fun f g => LinearMap.ext fun x => by
    have h : ∀ y ∈ TangleJacobiSpace.gradedPart R (.twist 0) n, y = 0 := by
      rw [gradedPart_empty R hn]; exact fun y hy => (Submodule.mem_bot R).1 hy
    have hx : x = 0 := Subtype.ext (h x x.2)
    rw [hx, map_zero, map_zero]⟩

/-- Each strand of the algebra's skeleton `linesCircles n 0` runs from the bottom point to the top
point with its number. A twisted skeleton (arc `k` ending at top point `k + 1`) fails.
Catalogue: qt-def-algebra-of-closed-jacobi-diagrams-for-string-links. -/
theorem strands_ends :
    (TangleSkeleton.linesCircles 2 0).ends (⟨0, by decide⟩, true) = .inl ⟨0, by decide⟩ ∧
      (TangleSkeleton.linesCircles 2 0).ends (⟨1, by decide⟩, false) =
        .inr ⟨1, by decide⟩ :=
  ⟨rfl, rfl⟩

/-- On every number `n` of strands, arc `j` starts (`false`) at bottom point `j` and ends (`true`)
at top point `j`: every strand runs up.
Catalogue: qt-def-algebra-of-closed-jacobi-diagrams-for-string-links. -/
theorem linesCircles_arc_up (n : ℕ) (j : Fin n) :
    (TangleSkeleton.linesCircles n 0).ends (j, false) = .inr j ∧
      (TangleSkeleton.linesCircles n 0).ends (j, true) = .inl j :=
  ⟨rfl, rfl⟩

/-- On one upward strand, the isolated chord (feet at positions `0`, `1`) is a tangle
diagram, and the vacuum theta graph is not (none of its components meets the strand). A carrier
without the component condition, or one with no diagram at all, fails.
Catalogue: qt-def-jacobi-diagram-with-a-tangle-skeleton. -/
theorem test_tangleDiagram_strand :
    (∃ A : TangleJacobiDiagram (.twist 1), A.1 = footChord (.inr ⟨0, Nat.one_pos⟩)) ∧
      ¬ ∃ A : TangleJacobiDiagram (.twist 1), A.1 = theta :=
  ⟨⟨⟨footChord (.inr ⟨0, Nat.one_pos⟩), chord_isBC⟩, rfl⟩,
    fun ⟨A, h⟩ => tangleJacobiDiagram_ne_theta A h⟩

/-- In `C(X)` over `ℚ` for one strand, the class of the isolated chord differs from the
class of the empty diagram: the coefficient of the empty diagram, which every STU and renaming
relator leaves at `0`, is `0` on the chord and `1` on the empty diagram. A space that collapses
(the zero module, or a quotient by everything) fails.
Catalogue: qt-def-space-of-closed-jacobi-diagrams-with-skeleton-x. -/
theorem test_tangleSpace_chord_ne_empty :
    ∃ A B : TangleJacobiDiagram (.twist 1), A.1 = footChord (.inr ⟨0, Nat.one_pos⟩) ∧
      B.1 = emptyDiagram ∧
      (Submodule.Quotient.mk (Finsupp.single A (1 : ℚ)) : TangleJacobiSpace ℚ (.twist 1)) ≠
        Submodule.Quotient.mk (Finsupp.single B 1) := by
  refine ⟨⟨footChord (.inr ⟨0, Nat.one_pos⟩), chord_isBC⟩, ⟨emptyDiagram, emptyDiagram_isBC⟩,
    rfl, rfl, fun h => ?_⟩
  have := congrArg tangleEmptyCoeff h
  simp [tangleEmptyCoeff, emptyCoeff_single, emptyDiagram, footChord, chord,
    Finsupp.lmapDomain_apply, Finsupp.mapDomain_single] at this

/-- On one strand, `C₁(X)` holds the class of the isolated chord (two feet, no trivalent
vertex: degree `(0 / 3 + 2) / 2 = 1`) and not the class of the empty diagram (degree `0`): the
coefficient of the empty diagram vanishes on `C₁(X)` and is `1` on the empty diagram. A filtration
(degree at most `n`) in place of the grading, or the whole space, fails.
Catalogue: qt-def-space-of-closed-jacobi-diagrams-with-skeleton-x. -/
theorem test_gradedPart_one :
    ∃ A B : TangleJacobiDiagram (.twist 1), A.1 = footChord (.inr ⟨0, Nat.one_pos⟩) ∧
      B.1 = emptyDiagram ∧
      (Submodule.Quotient.mk (Finsupp.single A (1 : ℚ)) : TangleJacobiSpace ℚ (.twist 1)) ∈
        TangleJacobiSpace.gradedPart ℚ (.twist 1) 1 ∧
      (Submodule.Quotient.mk (Finsupp.single B (1 : ℚ)) : TangleJacobiSpace ℚ (.twist 1)) ∉
        TangleJacobiSpace.gradedPart ℚ (.twist 1) 1 := by
  classical
  refine ⟨⟨footChord (.inr ⟨0, Nat.one_pos⟩), chord_isBC⟩, ⟨emptyDiagram, emptyDiagram_isBC⟩,
    rfl, rfl, Submodule.subset_span ⟨⟨⟨footChord (.inr ⟨0, Nat.one_pos⟩), chord_isBC⟩,
      by decide⟩, rfl⟩, fun h => ?_⟩
  have hle : TangleJacobiSpace.gradedPart ℚ (.twist 1) 1 ≤ LinearMap.ker tangleEmptyCoeff := by
    rw [TangleJacobiSpace.gradedPart, Submodule.span_le]
    rintro _ ⟨⟨D, hD⟩, rfl⟩
    have hne : D.1.ends ≠ ∅ := fun hE => by simp [JacobiDiagram.degree, hE] at hD
    simp [tangleEmptyCoeff, emptyCoeff_single, hne, Finsupp.lmapDomain_apply,
      Finsupp.mapDomain_single]
  have := LinearMap.mem_ker.1 (hle h)
  simp [tangleEmptyCoeff, emptyCoeff_single, emptyDiagram, Finsupp.lmapDomain_apply,
    Finsupp.mapDomain_single] at this

/-- On one strand there is a nonzero weight system of degree `1`. It is `1` on every
diagram without trivalent vertices and `0` on the others: an STU relator `S - T + U` has `0` on
`S` (its vertex `v`) and equal values on `T` and `U` (they differ by two feet), a renaming keeps
trivalent vertices; its value on the isolated chord, which lies in `C₁(X)`, is `1`. A space of
weight systems with one element (a collapsed `C₁(X)`, or `PUnit`) fails.
Catalogue: qt-def-weight-system-of-a-tangle-invariant. -/
theorem test_weightSystem_degree_one :
    ∃ w : TangleWeightSystem ℚ (.twist 1) 1, w ≠ 0 := by
  classical
  let g : (JacobiDiagram (.twist 1) Empty →₀ ℚ) →ₗ[ℚ] ℚ :=
    Finsupp.linearCombination ℚ fun D => if ∀ v k, HalfEdge.inner v k ∉ D.ends then 1 else 0
  have hg : ∀ D, g (.single D 1) = if ∀ v k, HalfEdge.inner v k ∉ D.ends then 1 else 0 :=
    fun D => by simp [g]
  have hrel : ∀ r, Relator ℚ false r → g r = 0 := by
    intro r h
    cases h with
    | @iso D D' h =>
      obtain ⟨σ, hσ, hv, hl, φ, hf, -⟩ := h
      have key : (∀ v k, HalfEdge.inner v k ∉ D.ends) ↔
          ∀ v k, HalfEdge.inner v k ∉ D'.ends := by
        constructor
        · intro hD w k hw
          obtain ⟨e, he⟩ := σ.surjective (.inner w k)
          rw [← he, mem_of_relabel hσ] at hw
          rcases e with ⟨v, k'⟩ | ⟨y, n⟩ | ⟨j, t⟩
          · exact hD v k' hw
          · exact y.elim
          · rw [hf] at he; cases he
        · intro hD' v k hvk
          obtain ⟨w, r, hw⟩ := hv v
          have := (mem_of_relabel hσ (.inner v k)).2 hvk
          rw [hw] at this
          exact hD' w _ this
      simp [map_sub, hg, key]
    | as h => cases h
    | ihx h => cases h
    | @stu S T U h =>
      obtain ⟨v, j, t, t', -, hp, -, hTU, -⟩ := h
      have hS : ¬ ∀ v k, HalfEdge.inner v k ∉ S.ends := fun hS => by
        have := (S.pair_eq_self _).2 (hS v 0)
        rw [hp] at this
        cases this
      have key : (∀ v k, HalfEdge.inner v k ∉ T.ends) ↔
          ∀ v k, HalfEdge.inner v k ∉ U.ends := by
        refine forall_congr' fun w => forall_congr' fun k => not_congr ?_
        have := mem_of_relabel hTU (.inner w k)
        simp only [Equiv.swap_apply_def, reduceCtorEq, if_false] at this
        exact this.symm
      simp [map_add, map_sub, hg, hS, key]
  let G : TangleJacobiSpace ℚ (.twist 1) →ₗ[ℚ] ℚ :=
    Submodule.liftQ _ (g.comp (Finsupp.lmapDomain ℚ ℚ Subtype.val)) <|
      Submodule.span_le.2 fun r hr => LinearMap.mem_ker.2 (by
        simpa [Finsupp.lmapDomain_apply] using hrel _ hr)
  have hmem : (Submodule.Quotient.mk (Finsupp.single (⟨footChord (.inr ⟨0, Nat.one_pos⟩),
      chord_isBC⟩ : TangleJacobiDiagram (.twist 1)) (1 : ℚ)) : TangleJacobiSpace ℚ (.twist 1)) ∈
      TangleJacobiSpace.gradedPart ℚ (.twist 1) 1 :=
    Submodule.subset_span ⟨⟨⟨footChord (.inr ⟨0, Nat.one_pos⟩), chord_isBC⟩, by decide⟩, rfl⟩
  refine ⟨G.domRestrict _, fun h => ?_⟩
  have := LinearMap.congr_fun h ⟨_, hmem⟩
  simp [G, hg, footChord, chord, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single] at this

/-- `n` parallel chords on the component `j`: feet at the positions `0, …, 2n - 1`, the
foot at `2i` joined to the foot at `2i + 1`. -/
def parallelChords [DecidableEq Y] (j : Fin X.circles ⊕ Fin X.arcs) (n : ℕ) :
    JacobiDiagram X Y where
  ends := (Finset.range (2 * n)).image (HalfEdge.foot j)
  pair
    | .foot j' t =>
      if j' = j ∧ t < 2 * n then .foot j' (if t % 2 = 0 then t + 1 else t - 1) else .foot j' t
    | e => e
  pair_pair := by
    rintro (_ | _ | ⟨j', t⟩)
    · rfl
    · rfl
    · by_cases h : j' = j ∧ t < 2 * n
      · obtain ⟨rfl, ht⟩ := h
        by_cases h2 : t % 2 = 0
        · have h3 : t + 1 < 2 * n := by omega
          have h4 : ¬ (t + 1) % 2 = 0 := by omega
          simp [ht, h2, h3, h4]
        · have h3 : t - 1 < 2 * n := by omega
          have h4 : (t - 1) % 2 = 0 := by omega
          have h5 : t - 1 + 1 = t := by omega
          simp [ht, h2, h3, h4, h5]
      · simp [h]
  pair_eq_self := by
    rintro (_ | _ | ⟨j', t⟩)
    · simp
    · simp
    · by_cases h : j' = j ∧ t < 2 * n
      · obtain ⟨rfl, ht⟩ := h
        by_cases h2 : t % 2 = 0
        · simp [ht, h2]
        · have h3 : t - 1 ≠ t := by omega
          simp [ht, h2, h3]
      · have h' : ¬ (t < 2 * n ∧ j = j') := fun ⟨a, b⟩ => h ⟨b.symm, a⟩
        simp [h, h']
  inner_mem v k k' h := by simp at h

/-- The source's convention for the degree: a tangle chord diagram (every vertex on the skeleton)
with `n` chords has degree `n`. For every `n` the `n` parallel chords on a component are a tangle
diagram with `2n` vertices, all on the skeleton, and of degree `n`; for `n = 1` this is the
isolated chord. A degree that counts the boundary points of the skeleton, or chord ends instead
of chords, fails.
Catalogue: qt-def-jacobi-diagram-with-a-tangle-skeleton. -/
theorem degree_parallelChords (j : Fin X.circles ⊕ Fin X.arcs) (n : ℕ) :
    ∃ D : TangleJacobiDiagram X, D.1 = parallelChords j n ∧ D.1.ends.card = 2 * n ∧
      (∀ e ∈ D.1.ends, e.isInner = false) ∧ D.1.degree = n := by
  have hin : ∀ e ∈ (parallelChords j n : JacobiDiagram X Empty).ends, e.isInner = false := by
    intro e he
    obtain ⟨t, -, rfl⟩ := Finset.mem_image.1 he
    rfl
  have hcard : (parallelChords j n : JacobiDiagram X Empty).ends.card = 2 * n := by
    change ((Finset.range (2 * n)).image (HalfEdge.foot j)).card = 2 * n
    rw [Finset.card_image_of_injective _ fun a b h => (HalfEdge.foot.inj h).2, Finset.card_range]
  refine ⟨⟨parallelChords j n, fun e he => ⟨e, hin e he, .refl⟩⟩, rfl, hcard, hin, ?_⟩
  have h1 : (parallelChords j n : JacobiDiagram X Empty).ends.filter (·.isInner) = ∅ :=
    Finset.filter_eq_empty_iff.2 fun e he => by simp [hin e he]
  have h2 : (parallelChords j n : JacobiDiagram X Empty).ends.filter (!·.isInner) =
      (parallelChords j n : JacobiDiagram X Empty).ends :=
    Finset.filter_true_of_mem fun e he => by simp [hin e he]
  change ((Finset.filter _ (parallelChords j n : JacobiDiagram X Empty).ends).card / 3 +
    (Finset.filter _ (parallelChords j n : JacobiDiagram X Empty).ends).card) / 2 = n
  rw [h1, h2, hcard]
  simp

/-- One parallel chord is the isolated chord with feet at the positions `0` and `1`.
Catalogue: qt-def-jacobi-diagram-with-a-tangle-skeleton. -/
theorem parallelChords_one [DecidableEq Y] (j : Fin X.circles ⊕ Fin X.arcs) :
    (parallelChords j 1 : JacobiDiagram X Y) = footChord j :=
  ext_of_pair fun e => by
    rcases e with _ | _ | ⟨j', t⟩
    · rfl
    · rfl
    · change (if j' = j ∧ t < 2 * 1 then HalfEdge.foot j' (if t % 2 = 0 then t + 1 else t - 1)
        else HalfEdge.foot j' t) = if HalfEdge.foot j' t = .foot j 0 then .foot j 1
          else if HalfEdge.foot j' t = .foot j 1 then .foot j 0 else .foot j' t
      by_cases hj : j' = j
      · subst hj
        rcases t with _ | _ | t
        · simp
        · simp
        · have h1 : ¬ t + 1 + 1 < 2 * 1 := by omega
          simp [h1]
      · simp [hj]

end JacobiDiagram.MixedSanity

namespace JacobiDiagram.MixedSanity

section TrivalentVertices

variable {X : TangleSkeleton} {Y : Type*}

/-- The diagram whose half-edges in use are the values of the injective family `f`, the
half-edge `f i` being glued to `f (τ i)` for an involution `τ` without fixed point. -/
def ofInvolution {n : ℕ} (f : Fin n → HalfEdge X Y) (hf : Function.Injective f)
    (τ : Fin n → Fin n) (hτ : ∀ i, τ (τ i) = i) (hτ' : ∀ i, τ i ≠ i)
    (hv : ∀ i v k k', f i = .inner v k → ∃ i', f i' = .inner v k') : JacobiDiagram X Y := by
  classical
  exact
  { ends := Finset.univ.image f
    pair := fun e => if h : ∃ i, f i = e then f (τ h.choose) else e
    pair_pair := fun e => by
      by_cases h : ∃ i, f i = e
      · have h' : ∃ i, f i = f (τ h.choose) := ⟨_, rfl⟩
        rw [dif_pos h, dif_pos h', hf h'.choose_spec, hτ, h.choose_spec]
      · rw [dif_neg h, dif_neg h]
    pair_eq_self := fun e => by
      by_cases h : ∃ i, f i = e
      · rw [dif_pos h]
        refine iff_of_false (fun he => hτ' h.choose (hf (he.trans h.choose_spec.symm))) ?_
        obtain ⟨i, rfl⟩ := h
        simp
      · rw [dif_neg h]
        refine iff_of_true rfl fun he => h ?_
        obtain ⟨i, -, hi⟩ := Finset.mem_image.1 he
        exact ⟨i, hi⟩
    inner_mem := fun v k k' h => by
      obtain ⟨i, -, hi⟩ := Finset.mem_image.1 h
      obtain ⟨i', hi'⟩ := hv i v k k' hi
      exact Finset.mem_image.2 ⟨i', Finset.mem_univ _, hi'⟩ }

/-- The pairing of `ofInvolution`. -/
theorem ofInvolution_pair {n : ℕ} {f : Fin n → HalfEdge X Y} {hf τ hτ hτ' hv} (i : Fin n) :
    (ofInvolution f hf τ hτ hτ' hv).pair (f i) = f (τ i) := by
  classical
  have h : ∃ j, f j = f i := ⟨i, rfl⟩
  show (if h : ∃ j, f j = f i then f (τ h.choose) else f i) = f (τ i)
  rw [dif_pos h, hf h.choose_spec]

/-- The half-edges in use of `ofInvolution`. -/
theorem mem_ofInvolution_ends {n : ℕ} {f : Fin n → HalfEdge X Y} {hf τ hτ hτ' hv}
    {e : HalfEdge X Y} : e ∈ (ofInvolution f hf τ hτ hτ' hv).ends ↔ ∃ i, f i = e := by
  classical
  show e ∈ Finset.univ.image f ↔ _
  simp

/-- A diagram `ofInvolution` is boundary connected when every half-edge in use is a
univalent one, or is glued to one, or shares its vertex with a half-edge glued to one. -/
theorem ofInvolution_isBC {n : ℕ} {f : Fin n → HalfEdge X Y} {hf τ hτ hτ' hv}
    (h : ∀ i, (f i).isInner = false ∨ (f (τ i)).isInner = false ∨
      ∃ v k k' j, f i = .inner v k ∧ f j = .inner v k' ∧ (f (τ j)).isInner = false) :
    (ofInvolution f hf τ hτ hτ' hv).IsBoundaryConnected := by
  intro e he
  obtain ⟨i, rfl⟩ := mem_ofInvolution_ends.1 he
  rcases h i with h1 | h1 | ⟨v, k, k', j, h1, h2, h3⟩
  · exact ⟨f i, h1, .refl⟩
  · exact ⟨f (τ i), h1, .single (Or.inl (ofInvolution_pair i).symm)⟩
  · refine ⟨f (τ j), h3, .tail (.single (Or.inr ⟨v, k, k', h1, h2⟩)) (Or.inl ?_)⟩
    exact (ofInvolution_pair j).symm

/-- The ten half-edges of the H diagram on the component `j`: two trivalent vertices
`0`, `1` and four feet on `j`. -/
def hEnds (j : Fin X.circles ⊕ Fin X.arcs) : Fin 10 → HalfEdge X Y :=
  ![.inner 0 0, .inner 0 1, .inner 0 2, .inner 1 0, .inner 1 1, .inner 1 2,
    .foot j 0, .foot j 1, .foot j 2, .foot j 3]

/-- The gluing of the H diagram: the slots `0` of the two vertices are joined by the
middle edge, the slots `1`, `2` of the vertex `0` end at the feet `0`, `1`, those of the vertex `1`
at the feet `2`, `3`. -/
def hGlue : Fin 10 → Fin 10 := ![3, 6, 7, 0, 8, 9, 1, 2, 4, 5]

/-- The ten half-edges of the H diagram are distinct. -/
theorem hEnds_injective (j : Fin X.circles ⊕ Fin X.arcs) :
    Function.Injective (hEnds (Y := Y) j) := by
  intro a b h
  fin_cases a <;> fin_cases b <;> first | rfl | (simp [hEnds] at h)

/-- The H diagram on the component `j`. -/
def hDiagram (j : Fin X.circles ⊕ Fin X.arcs) : JacobiDiagram X Y :=
  ofInvolution (hEnds j) (hEnds_injective j) hGlue (by decide) (by decide) (by
    intro i v k k' h
    fin_cases i <;> simp [hEnds] at h <;> obtain ⟨rfl, rfl⟩ := h <;>
      fin_cases k' <;> first
        | exact ⟨0, rfl⟩ | exact ⟨1, rfl⟩ | exact ⟨2, rfl⟩
        | exact ⟨3, rfl⟩ | exact ⟨4, rfl⟩ | exact ⟨5, rfl⟩)

/-- The H diagram is boundary connected: from the middle edge a foot is reached around a
trivalent vertex. -/
theorem hDiagram_isBC (j : Fin X.circles ⊕ Fin X.arcs) :
    (hDiagram (Y := Y) j).IsBoundaryConnected :=
  ofInvolution_isBC fun i => by
    fin_cases i
    · exact Or.inr (Or.inr ⟨0, 0, 1, 1, rfl, rfl, rfl⟩)
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr ⟨1, 0, 1, 4, rfl, rfl, rfl⟩)
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inl rfl)
    · exact Or.inl rfl
    · exact Or.inl rfl
    · exact Or.inl rfl
    · exact Or.inl rfl

/-- The pairing of the H diagram. -/
theorem hDiagram_pair (j : Fin X.circles ⊕ Fin X.arcs) (i : Fin 10) :
    (hDiagram (Y := Y) j).pair (hEnds j i) = hEnds j (hGlue i) :=
  ofInvolution_pair i

/-- Counting the half-edges in use of the H diagram with a property. -/
theorem hDiagram_card_filter (j : Fin X.circles ⊕ Fin X.arcs) (p : HalfEdge X Y → Bool) :
    ((hDiagram (Y := Y) j).ends.filter fun e => p e = true).card =
      (Finset.univ.filter fun i : Fin 10 => p (hEnds j i) = true).card := by
  classical
  rw [show (hDiagram (Y := Y) j).ends = Finset.univ.image (hEnds j) from rfl,
    Finset.filter_image, Finset.card_image_of_injective _ (hEnds_injective j)]

/-- The number of half-edges in use and the degree of the H diagram. -/
theorem hDiagram_card_degree (j : Fin X.circles ⊕ Fin X.arcs) :
    (hDiagram (Y := Y) j).ends.card = 10 ∧ (hDiagram (Y := Y) j).degree = 3 := by
  refine ⟨?_, ?_⟩
  · classical
    rw [show (hDiagram (Y := Y) j).ends = Finset.univ.image (hEnds j) from rfl,
      Finset.card_image_of_injective _ (hEnds_injective j)]
    rfl
  · rw [JacobiDiagram.degree, hDiagram_card_filter j (·.isInner),
      hDiagram_card_filter j (fun e => !e.isInner)]
    have h : ∀ i : Fin 10, (hEnds (Y := Y) j i).isInner = decide (i.val < 6) := by
      intro i; fin_cases i <;> rfl
    simp only [h]
    decide

/-- The H diagram on a component `j` of any skeleton is a tangle Jacobi diagram: two trivalent
vertices joined by an edge (the slots `0`), the four remaining slots ending at the feet `0`, `1`,
`2`, `3` of `j`.  It has ten half-edges (two trivalent vertices and four feet, six vertices in
all) and degree `3`.  The two half-edges of the middle edge lie at trivalent vertices: a foot is
reached from them only around a vertex, so a carrier whose components must reach the skeleton
along edges alone does not contain this diagram. -/
theorem exists_tangleJacobiDiagram_h (X : TangleSkeleton) (j : Fin X.circles ⊕ Fin X.arcs) :
    ∃ D : TangleJacobiDiagram X,
      D.1.pair (.inner 0 0) = .inner 1 0 ∧ D.1.pair (.inner 0 1) = .foot j 0 ∧
      D.1.pair (.inner 0 2) = .foot j 1 ∧ D.1.pair (.inner 1 1) = .foot j 2 ∧
      D.1.pair (.inner 1 2) = .foot j 3 ∧ D.1.ends.card = 10 ∧ D.1.degree = 3 :=
  ⟨⟨hDiagram j, hDiagram_isBC j⟩, hDiagram_pair j 0, hDiagram_pair j 1, hDiagram_pair j 2,
    hDiagram_pair j 4, hDiagram_pair j 5, (hDiagram_card_degree j).1,
    (hDiagram_card_degree j).2⟩

/-- The class of the H diagram on a component `j` lies in the part of degree `3` of the space of
tangle Jacobi diagrams on any skeleton: the H diagram, with the proof that each of its components
reaches a foot, is a member of the carrier, and its degree is `3`. -/
theorem mk_hDiagram_mem_gradedPart (X : TangleSkeleton) (j : Fin X.circles ⊕ Fin X.arcs) :
    (Submodule.Quotient.mk (Finsupp.single
        (⟨hDiagram j, hDiagram_isBC j⟩ : TangleJacobiDiagram X) (1 : ℚ)) :
      TangleJacobiSpace ℚ X) ∈ TangleJacobiSpace.gradedPart ℚ X 3 :=
  Submodule.subset_span ⟨⟨⟨hDiagram j, hDiagram_isBC j⟩, (hDiagram_card_degree j).2⟩, rfl⟩

/-- A chord on a component `j` together with a theta graph off the skeleton is not a tangle Jacobi
diagram: no diagram of the carrier has the feet `0`, `1` of `j` joined by an edge and two
trivalent vertices `0`, `1` joined slot by slot.  The theta graph is a connected component that
does not meet the skeleton, although another component does: it is every component, not some
component, that has to reach a foot. -/
theorem not_exists_tangleJacobiDiagram_chord_theta (X : TangleSkeleton)
    (j : Fin X.circles ⊕ Fin X.arcs) :
    ¬ ∃ D : TangleJacobiDiagram X,
      D.1.pair (.foot j 0) = .foot j 1 ∧ D.1.pair (.inner 0 0) = .inner 1 0 ∧
      D.1.pair (.inner 0 1) = .inner 1 1 ∧ D.1.pair (.inner 0 2) = .inner 1 2 := by
  rintro ⟨D, -, h0, h1, h2⟩
  have hp : ∀ k : Fin 3, D.1.pair (.inner 0 k) = .inner 1 k := by
    intro k; fin_cases k <;> assumption
  have hp' : ∀ k : Fin 3, D.1.pair (.inner 1 k) = .inner 0 k := fun k => by
    rw [← hp k, D.1.pair_pair]
  have hmem : (.inner 0 0 : HalfEdge X Empty) ∈ D.1.ends := by
    by_contra hn
    have := (D.1.pair_eq_self _).2 hn
    rw [h0] at this
    exact absurd this (by simp)
  obtain ⟨e', he', hr⟩ := D.2 _ hmem
  suffices ∃ v k, e' = .inner v k ∧ v < 2 by
    obtain ⟨v, k, rfl, -⟩ := this
    simp [HalfEdge.isInner] at he'
  clear he'
  induction hr with
  | refl => exact ⟨0, 0, rfl, by omega⟩
  | @tail b c _ hbc ih =>
    obtain ⟨v, k, rfl, hv⟩ := ih
    rcases hbc with rfl | ⟨v', k', k'', hb, rfl⟩
    · obtain rfl | rfl : v = 0 ∨ v = 1 := by omega
      · exact ⟨1, k, hp k, by omega⟩
      · exact ⟨0, k, hp' k, by omega⟩
    · obtain ⟨rfl, -⟩ := HalfEdge.inner.inj hb
      exact ⟨v, k'', rfl, hv⟩

end TrivalentVertices

end JacobiDiagram.MixedSanity

namespace JacobiDiagram.MixedSanity

end JacobiDiagram.MixedSanity

namespace JacobiDiagram.MixedSanity

section Decomposition

/-- The part of degree `n` of a formal combination of tangle diagrams. -/
def tangleDegreeComponent (R : Type*) [CommRing R] (X : TangleSkeleton) (n : ℕ) :
    (TangleJacobiDiagram X →₀ R) →ₗ[R] TangleJacobiDiagram X →₀ R :=
  Finsupp.linearCombination R fun D => if D.1.degree = n then Finsupp.single D 1 else 0

/-- The relators of `C(X)` are homogeneous (an isomorphism keeps the degree, and the
three diagrams of an STU relation have the same degree), so taking the part of degree `n` keeps
their span. -/
theorem span_relator_le_comap_tangleDegreeComponent (R : Type*) [CommRing R] (X : TangleSkeleton)
    (n : ℕ) :
    Submodule.span R {r : TangleJacobiDiagram X →₀ R |
        Relator R false (r.mapDomain Subtype.val)} ≤
      (Submodule.span R {r : TangleJacobiDiagram X →₀ R |
        Relator R false (r.mapDomain Subtype.val)}).comap (tangleDegreeComponent R X n) := by
  refine Submodule.span_le.2 fun r hr => ?_
  have hcomm : (Finsupp.lmapDomain R R Subtype.val) ∘ₗ tangleDegreeComponent R X n =
      (Finsupp.linearCombination R fun D : JacobiDiagram X Empty =>
        if D.degree = n then Finsupp.single D (1 : R) else 0) ∘ₗ
          Finsupp.lmapDomain R R Subtype.val := by
    refine Finsupp.lhom_ext fun D b => ?_
    simp only [LinearMap.comp_apply, tangleDegreeComponent, Finsupp.lmapDomain_apply,
      Finsupp.linearCombination_single, Finsupp.mapDomain_single]
    split_ifs
    · rw [Finsupp.mapDomain_smul, Finsupp.mapDomain_single]
    · rw [smul_zero, Finsupp.mapDomain_zero, smul_zero]
  have hc := LinearMap.congr_fun hcomm r
  simp only [LinearMap.comp_apply, Finsupp.lmapDomain_apply] at hc
  rcases Relator.degreePart_eq (R := R) hr n with h | h
  · rw [h] at hc
    exact Submodule.subset_span (show Relator R false _ from hc ▸ hr)
  · rw [h] at hc
    have h0 : tangleDegreeComponent R X n r = 0 :=
      Finsupp.mapDomain_injective Subtype.val_injective (by rw [hc, Finsupp.mapDomain_zero])
    rw [SetLike.mem_coe, Submodule.mem_comap, h0]
    exact Submodule.zero_mem _

/-- The projection of `C(X)` onto its diagrams of degree `n`. -/
def tangleDegreeProjection (R : Type*) [CommRing R] (X : TangleSkeleton) (n : ℕ) :
    TangleJacobiSpace R X →ₗ[R] TangleJacobiSpace R X :=
  Submodule.mapQ _ _ (tangleDegreeComponent R X n)
    (span_relator_le_comap_tangleDegreeComponent R X n)

/-- The projection keeps the class of a diagram of degree `n` and kills the class of a
diagram of another degree. -/
theorem tangleDegreeProjection_mk (R : Type*) [CommRing R] {X : TangleSkeleton} (n : ℕ)
    (D : TangleJacobiDiagram X) :
    tangleDegreeProjection R X n (Submodule.Quotient.mk (.single D 1)) =
      if D.1.degree = n then Submodule.Quotient.mk (.single D 1) else 0 := by
  rw [tangleDegreeProjection, Submodule.mapQ_apply, tangleDegreeComponent,
    Finsupp.linearCombination_single, one_smul]
  split_ifs
  · rfl
  · rfl

/-- On `Cₘ(X)` the projection onto degree `n` is the identity for `m = n` and zero
otherwise. -/
theorem tangleDegreeProjection_of_mem (R : Type*) [CommRing R] {X : TangleSkeleton} {n m : ℕ}
    {x : TangleJacobiSpace R X} (hx : x ∈ TangleJacobiSpace.gradedPart R X m) :
    tangleDegreeProjection R X n x = if m = n then x else 0 := by
  rw [TangleJacobiSpace.gradedPart] at hx
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨⟨D, hD⟩, rfl⟩ := hy
    rw [tangleDegreeProjection_mk, hD]
  | zero => rw [map_zero, ite_self]
  | add y z _ _ hy hz => rw [map_add, hy, hz]; split_ifs <;> simp
  | smul c y _ hy => rw [map_smul, hy]; split_ifs <;> simp

/-- `C(X)` is the sum of its parts `Cₙ(X)`: the class of every diagram lies in the part of its
degree. A grading that leaves some diagram without a degree fails.
Catalogue: qt-def-space-of-closed-jacobi-diagrams-with-skeleton-x. -/
theorem iSup_gradedPart (R : Type*) [CommRing R] (X : TangleSkeleton) :
    ⨆ n, TangleJacobiSpace.gradedPart R X n = ⊤ := by
  rw [eq_top_iff]
  rintro x -
  obtain ⟨r, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  induction r using Finsupp.induction_linear with
  | zero => exact zero_mem _
  | add f g hf hg => exact add_mem hf hg
  | single D c =>
    have h : (Finsupp.single D c : TangleJacobiDiagram X →₀ R) = c • Finsupp.single D 1 := by
      rw [Finsupp.smul_single, smul_eq_mul, mul_one]
    rw [h, Submodule.Quotient.mk_smul]
    exact Submodule.smul_mem _ _ (Submodule.mem_iSup_of_mem D.1.degree
      (Submodule.subset_span ⟨⟨D, rfl⟩, rfl⟩))

/-- The parts `Cₙ(X)` are independent: an element of `Cₙ(X)` that is a sum of elements of the
other parts is zero (the relators are homogeneous, so `C(X)` projects onto each degree). A
filtration (degree at most `n`, or at least `n`) in place of the grading fails.
Catalogue: qt-def-space-of-closed-jacobi-diagrams-with-skeleton-x. -/
theorem iSupIndep_gradedPart (R : Type*) [CommRing R] (X : TangleSkeleton) :
    iSupIndep (TangleJacobiSpace.gradedPart R X) := by
  intro n
  rw [Submodule.disjoint_def]
  intro x hx hx'
  have h1 := tangleDegreeProjection_of_mem R (n := n) hx
  rw [if_pos rfl] at h1
  have hle : (⨆ m, ⨆ (_ : m ≠ n), TangleJacobiSpace.gradedPart R X m) ≤
      LinearMap.ker (tangleDegreeProjection R X n) :=
    iSup₂_le fun m hm y hy => LinearMap.mem_ker.2 (by
      rw [tangleDegreeProjection_of_mem R hy, if_neg hm])
  rw [← h1, LinearMap.mem_ker.1 (hle hx')]

/-- `C(X)` is the direct sum of its parts `Cₙ(X)`, for every skeleton and every ring of
coefficients.
Catalogue: qt-def-space-of-closed-jacobi-diagrams-with-skeleton-x. -/
theorem isInternal_gradedPart (R : Type*) [CommRing R] (X : TangleSkeleton) :
    DirectSum.IsInternal (TangleJacobiSpace.gradedPart R X) :=
  (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).2
    ⟨iSupIndep_gradedPart R X, iSup_gradedPart R X⟩

/-- `C₀(X)` is spanned by the class of the empty diagram, for every skeleton: a diagram of degree
`0` has no vertex at all. A filtration by "degree at least `n`" in place of the grading, for
which the part of degree `0` is everything, fails.
Catalogue: qt-def-space-of-closed-jacobi-diagrams-with-skeleton-x. -/
theorem gradedPart_zero (R : Type*) [CommRing R] (X : TangleSkeleton) :
    TangleJacobiSpace.gradedPart R X 0 = Submodule.span R
      {(Submodule.Quotient.mk (Finsupp.single (⟨emptyDiagram, emptyDiagram_isBC⟩ :
        TangleJacobiDiagram X) 1) : TangleJacobiSpace R X)} := by
  rw [TangleJacobiSpace.gradedPart]
  congr 1
  ext x
  constructor
  · rintro ⟨⟨D, hD⟩, rfl⟩
    have hE := ends_eq_empty_of_degree_eq_zero hD
    have hD' : D = ⟨emptyDiagram, emptyDiagram_isBC⟩ := Subtype.ext (ext_of_pair fun e => by
      rw [(ends_eq_empty_iff D.1).1 hE e]; rfl)
    exact Set.mem_singleton_iff.2 (by simp only [hD'])
  · rintro rfl
    exact ⟨⟨⟨emptyDiagram, emptyDiagram_isBC⟩, by simp [JacobiDiagram.degree, emptyDiagram]⟩,
      rfl⟩

end Decomposition

end JacobiDiagram.MixedSanity

namespace JacobiDiagram.MixedSanity

section Relations

/-- In `C(X)` equivalent diagrams have the same class, for every skeleton and every ring of
coefficients. The free module on the diagrams themselves (no relation at all) fails.
Catalogue: qt-def-space-of-closed-jacobi-diagrams-with-skeleton-x. -/
theorem tangleJacobiSpace_mk_eq_of_isIso (R : Type*) [CommRing R] {X : TangleSkeleton}
    {A B : TangleJacobiDiagram X} (h : IsIso A.1 B.1) :
    @Eq (TangleJacobiSpace R X) (Submodule.Quotient.mk (Finsupp.single A 1))
      (Submodule.Quotient.mk (Finsupp.single B 1)) := by
  rw [Submodule.Quotient.eq]
  refine Submodule.subset_span ?_
  show Relator R false (Finsupp.mapDomain Subtype.val (Finsupp.single A 1 - Finsupp.single B 1))
  rw [Finsupp.mapDomain_sub, Finsupp.mapDomain_single, Finsupp.mapDomain_single]
  exact Relator.iso h

/-- On one strand the chord with feet at the positions `0, 1` and the chord with feet at
the positions `0, 2` have the same class in `C(X)` (only the order of the feet along the strand
counts). A space spanned by the named diagrams themselves fails.
Catalogue: qt-def-space-of-closed-jacobi-diagrams-with-skeleton-x. -/
theorem test_tangleSpace_chord_shift (R : Type*) [CommRing R] :
    @Eq (TangleJacobiSpace R (.twist 1))
      (Submodule.Quotient.mk (Finsupp.single ⟨footChord (.inr ⟨0, by decide⟩), chord_isBC⟩ 1))
      (Submodule.Quotient.mk (Finsupp.single
        ⟨chord (.foot (.inr ⟨0, by decide⟩) 0) (.foot (.inr ⟨0, by decide⟩) 2) (by simp) rfl rfl,
          chord_isBC⟩ 1)) :=
  tangleJacobiSpace_mk_eq_of_isIso R isIso_chord_shift

/-- The chord with feet at positions `0`, `2` of the component `j`. -/
abbrev shiftedFootChord {X : TangleSkeleton} {Y : Type*} [DecidableEq Y]
    (j : Fin X.circles ⊕ Fin X.arcs) : JacobiDiagram X Y :=
  chord (.foot j 0) (.foot j 2) (by simp) rfl rfl

/-- The chords with feet at positions `0, 1` and at positions `0, 2` are two different
diagrams (the foot at position `1` is an end of the first alone). -/
@[simp]
theorem footChord_ne_shiftedFootChord {X : TangleSkeleton} {Y : Type*} [DecidableEq Y]
    (j : Fin X.circles ⊕ Fin X.arcs) :
    (footChord j : JacobiDiagram X Y) ≠ shiftedFootChord j := fun h => by
  have h1 : HalfEdge.foot j 1 ∈ (footChord j : JacobiDiagram X Y).ends := by
    simp [footChord, chord]
  rw [h] at h1
  simp [shiftedFootChord, chord] at h1

/-- In the free module on a set, with no relation imposed, two basis vectors have the same
class only if they are equal. -/
@[simp]
theorem mk_single_eq_mk_single_of_no_relation {ι R : Type*} [CommRing R] [Nontrivial R] (a b : ι) :
    @Eq ((ι →₀ R) ⧸ Submodule.span R {_r : ι →₀ R | False})
      (Submodule.Quotient.mk (Finsupp.single a 1)) (Submodule.Quotient.mk (Finsupp.single b 1)) ↔
        a = b := by
  rw [Submodule.Quotient.eq, Set.ofPred_false, Submodule.span_empty, Submodule.mem_bot, sub_eq_zero]
  exact ⟨fun h => Finsupp.single_left_injective one_ne_zero h, fun h => h ▸ rfl⟩

/-- Over `ℚ`, on one strand, the chord with feet at the positions `0, 1` and the chord with
feet at the positions `0, 2` are two different diagrams with one class in `C(X)`. The free module
on the diagrams, where no relation is imposed, fails (`free_chord_shift_ne`).
Catalogue: qt-def-space-of-closed-jacobi-diagrams-with-skeleton-x. -/
theorem test_tangleSpace_chord_shift_rat :
    @Eq (TangleJacobiSpace ℚ (.twist 1))
      (Submodule.Quotient.mk (Finsupp.single ⟨footChord (.inr ⟨0, Nat.one_pos⟩), chord_isBC⟩ 1))
      (Submodule.Quotient.mk (Finsupp.single
        ⟨shiftedFootChord (.inr ⟨0, Nat.one_pos⟩), chord_isBC⟩ 1)) :=
  test_tangleSpace_chord_shift ℚ

/-- Competitor: in the free module on the tangle diagrams of one strand, with no relation imposed,
the classes of these two chords differ. -/
theorem free_chord_shift_ne :
    @Ne ((TangleJacobiDiagram (.twist 1) →₀ ℚ) ⧸
        Submodule.span ℚ {_r : TangleJacobiDiagram (.twist 1) →₀ ℚ | False})
      (Submodule.Quotient.mk (Finsupp.single ⟨footChord (.inr ⟨0, Nat.one_pos⟩), chord_isBC⟩ 1))
      (Submodule.Quotient.mk (Finsupp.single
        ⟨shiftedFootChord (.inr ⟨0, Nat.one_pos⟩), chord_isBC⟩ 1)) := fun h =>
  footChord_ne_shiftedFootChord _
    (congrArg Subtype.val ((mk_single_eq_mk_single_of_no_relation _ _).1 h))

/-- The STU relation holds in `C(X)`, for every skeleton and every ring of coefficients: for a
triple `S`, `T`, `U` of the STU relation, the class of `S` is the class of `T` minus the class of
`U`. A space without the STU relation, or with `S = T + U`, fails.
Catalogue: qt-def-space-of-closed-jacobi-diagrams-with-skeleton-x. -/
theorem tangleJacobiSpace_stu (R : Type*) [CommRing R] {X : TangleSkeleton}
    {S T U : TangleJacobiDiagram X} (h : IsSTU S.1 T.1 U.1) :
    @Eq (TangleJacobiSpace R X) (Submodule.Quotient.mk (Finsupp.single S 1))
      (Submodule.Quotient.mk (Finsupp.single T 1) - Submodule.Quotient.mk (Finsupp.single U 1)) := by
  rw [← Submodule.Quotient.mk_sub, Submodule.Quotient.eq]
  refine Submodule.subset_span ?_
  show Relator R false (Finsupp.mapDomain Subtype.val
    (Finsupp.single S 1 - (Finsupp.single T 1 - Finsupp.single U 1)))
  rw [sub_sub_eq_add_sub, add_sub_right_comm, Finsupp.mapDomain_add, Finsupp.mapDomain_sub,
    Finsupp.mapDomain_single, Finsupp.mapDomain_single, Finsupp.mapDomain_single]
  exact Relator.stu h

/-- The STU relation at work on one circle, over `ℚ`. The tripod whose vertex is joined
to the feet at the positions `0, 2, 3` has, in `C(X)`, the class of the two nested chords (feet
`0, 3` and `1, 2` joined) minus the class of the two crossing chords (feet `0, 2` and `1, 3`
joined). The free module on the diagrams, in which the three classes are independent, fails.
Catalogue: qt-def-space-of-closed-jacobi-diagrams-with-skeleton-x. -/
theorem test_tangleSpace_stu_tripod :
    @Eq (TangleJacobiSpace ℚ 𝕎)
      (Submodule.Quotient.mk (Finsupp.single ⟨stuTripod, isBoundaryConnected_stuTripod⟩ 1))
      (Submodule.Quotient.mk (Finsupp.single
        ⟨LinearChordDiagram.nestedChords.toJacobiDiagram WilsonLoop.circle,
          LinearChordDiagram.isBoundaryConnected_toJacobiDiagram _ _⟩ 1) -
      Submodule.Quotient.mk (Finsupp.single
        ⟨LinearChordDiagram.crossedChords.toJacobiDiagram WilsonLoop.circle,
          LinearChordDiagram.isBoundaryConnected_toJacobiDiagram _ _⟩ 1)) :=
  tangleJacobiSpace_stu ℚ isSTU_stuTripod

end Relations

end JacobiDiagram.MixedSanity
