import Canon.Topology.Knot.FiniteType.LieWeightSystem.Graphical
import Mathlib.Algebra.Lie.Killing

noncomputable section

open scoped TensorProduct
open JacobiDiagram (HalfEdge)
open LieAlgebra.Orthogonal

attribute [local instance 100] LieRing.ofAssociativeRing

namespace GraphicalSanity

/-- The metric `2xy` on the abelian Lie algebra `ℚ`. -/
def twiceMul : LinearMap.BilinForm ℚ ℚ := (2 : ℚ) • LinearMap.mul ℚ ℚ

/-- The antisymmetric form `x₁y₂ - x₂y₁` on the abelian Lie algebra `ℚ × ℚ`. -/
def symplecticForm : LinearMap.BilinForm ℚ (ℚ × ℚ) :=
  LinearMap.mk₂ ℚ (fun x y => x.1 * y.2 - x.2 * y.1)
    (fun _ _ _ => by simp only [Prod.fst_add, Prod.snd_add]; ring)
    (fun _ _ _ => by simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring)
    (fun _ _ _ => by simp only [Prod.fst_add, Prod.snd_add]; ring)
    (fun _ _ _ => by simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring)

/-- The empty diagram on `p` lines and `k` circles. -/
def emptyDiagram {Y : Type*} (p k : ℕ) : JacobiDiagram (.linesCircles p k) Y where
  ends := ∅
  pair := id
  pair_pair _ := rfl
  pair_eq_self _ := by simp
  inner_mem _ _ _ h := by simp at h

/-- The strut: one dashed line between two free dashed ends with the labels `y` and `y'`. -/
def strut {Y : Type*} [DecidableEq Y] (y y' : Y) : JacobiDiagram (.linesCircles 0 0) Y where
  ends := {.leg y 0, .leg y' 1}
  pair := Equiv.swap (.leg y 0) (.leg y' 1)
  pair_pair _ := Equiv.swap_apply_self _ _ _
  pair_eq_self e := by
    simp only [Equiv.swap_apply_def, Finset.mem_insert, Finset.mem_singleton]
    split_ifs with h₀ h₁ <;> simp_all
  inner_mem _ _ _ h := by simp at h

/-- The line of the skeleton with one line and no circle. -/
abbrev arc0 :
    Fin (TangleSkeleton.linesCircles 1 0).circles ⊕ Fin (TangleSkeleton.linesCircles 1 0).arcs :=
  .inr ⟨0, Nat.one_pos⟩

/-- A chord with both feet on the line, at positions `0` and `1`. -/
def arcChord {Y : Type*} [DecidableEq Y] : JacobiDiagram (.linesCircles 1 0) Y where
  ends := {.foot arc0 0, .foot arc0 1}
  pair := Equiv.swap (.foot arc0 0) (.foot arc0 1)
  pair_pair _ := Equiv.swap_apply_self _ _ _
  pair_eq_self e := by
    simp only [Equiv.swap_apply_def, Finset.mem_insert, Finset.mem_singleton]
    split_ifs with h₀ h₁ <;> simp_all
  inner_mem _ _ _ h := by simp at h

/-- The Killing form of a Lie algebra with non-singular Killing form is a metric. -/
theorem killingForm_isLieMetric (K L : Type*) [Field K] [LieRing L] [LieAlgebra K L]
    [FiniteDimensional K L] [LieAlgebra.IsKilling K L] : (killingForm K L).IsLieMetric where
  isSymm := ⟨LieModule.traceForm_comm K L L⟩
  nondegenerate := LieAlgebra.IsKilling.killingForm_nondegenerate K L
  lieInvariant := LieModule.traceForm_lieInvariant K L L

/-- The zero form on a nonzero Lie algebra is not a metric. -/
theorem not_isLieMetric_zero (K L : Type*) [Field K] [LieRing L] [LieAlgebra K L] [Nontrivial L] :
    ¬ (0 : LinearMap.BilinForm K L).IsLieMetric := fun h => by
  obtain ⟨x, hx⟩ := exists_ne (0 : L)
  exact hx (h.nondegenerate.1 x fun _ => by simp)

/-- The antisymmetric (invariant, non-degenerate) form on `ℚ × ℚ` is not a metric. -/
theorem not_isLieMetric_symplecticForm : ¬ symplecticForm.IsLieMetric := fun h => by
  have := h.isSymm.eq (1, 0) (0, 1)
  norm_num [symplecticForm] at this

/-- `2xy` is a metric on the abelian Lie algebra `ℚ`. -/
theorem twiceMul_isLieMetric : twiceMul.IsLieMetric where
  isSymm := ⟨fun x y => by simp [twiceMul, mul_comm]⟩
  nondegenerate := ⟨fun x hx => by simpa [twiceMul] using hx 1,
    fun y hy => by simpa [twiceMul] using hy 1⟩
  lieInvariant x y z := by simp [twiceMul, Ring.lie_def, mul_comm]

/-- A metric, in the words of Bar-Natan: a symmetric form with no kernel such that
`t([z, x], y) + t(x, [z, y]) = 0`. -/
theorem isLieMetric_iff {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
    (B : LinearMap.BilinForm R L) :
    B.IsLieMetric ↔ (∀ x y, B x y = B y x) ∧ (∀ x, (∀ y, B x y = 0) → x = 0) ∧
      ∀ x y z : L, B ⁅z, x⁆ y + B x ⁅z, y⁆ = 0 :=
  ⟨fun h => ⟨h.isSymm.eq, h.nondegenerate.1, fun x y z =>
      (add_eq_zero_iff_eq_neg).2 (h.lieInvariant z x y)⟩,
    fun h => ⟨⟨h.1⟩, ⟨h.2.1, fun y hy => h.2.1 y fun x => (h.1 y x).trans (hy x)⟩,
      fun z x y => (add_eq_zero_iff_eq_neg).1 (h.2.2 x y z)⟩⟩

/-- The form of invariance of Chmutov, Duzhin and Mostovoy: `t([x, y], z) = t(x, [y, z])`. -/
theorem IsLieMetric.lie_apply {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
    {B : LinearMap.BilinForm R L} (h : B.IsLieMetric) (x y z : L) :
    B ⁅x, y⁆ z = B x ⁅y, z⁆ := by
  rw [← lie_skew x y, map_neg, LinearMap.neg_apply, h.lieInvariant y x z, neg_neg]

/-! ### Diagrams of the graphical calculus -/

/-- The empty diagram on `p` lines and `k` circles, beside `n` dashed circles. -/
def bareDiagram (p k n : ℕ) : LieAlgebraicDiagram :=
  ⟨(p, k), ⟨emptyDiagram p k, fun _ _ _ h => by simp [emptyDiagram] at h⟩, n⟩

/-- The strut whose free ends have the different marks or numbers `y` and `y'`. -/
def strutDiagram (y y' : Bool × ℕ) (h : y ≠ y') : LieAlgebraicDiagram :=
  ⟨(0, 0), ⟨strut y y', fun z n n' hn hn' => by
    simp only [strut, Finset.mem_insert, Finset.mem_singleton, HalfEdge.leg.injEq] at hn hn'
    rcases hn with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hn' with ⟨h', rfl⟩ | ⟨h', rfl⟩ <;>
      first | rfl | exact absurd h' h | exact absurd h'.symm h⟩, 0⟩

/-- The strut with both ends marked `𝔤`, or both `𝔤*`, or with one mark of each kind. -/
theorem exists_lieAlgebraicDiagram_two_legs (m m' : Bool) :
    ∃ D : LieAlgebraicDiagram, ∃ y y' n n', y ≠ y' ∧ y.1 = m ∧ y'.1 = m' ∧
      D.2.1.1.ends = {.leg y n, .leg y' n'} :=
  ⟨strutDiagram (m, 0) (m', 1) (by simp), (m, 0), (m', 1), 0, 1, by simp, rfl, rfl, rfl⟩

/-- `𝒟ᵃ` contains a diagram with two `r`-vertices on a directed line. -/
theorem exists_lieAlgebraicDiagram_arcChord :
    ∃ D : LieAlgebraicDiagram, D.1 = (1, 0) ∧ D.2.1.1.ends.card = 2 :=
  ⟨⟨(1, 0), ⟨arcChord, fun _ _ _ h => by simp [arcChord] at h⟩, 0⟩, rfl, by
    simp [arcChord]⟩

/-- A diagram of the graphical calculus without half-edges is the empty diagram on its skeleton. -/
theorem eq_bareDiagram (D : LieAlgebraicDiagram) (h : D.2.1.1.ends = ∅) :
    D = bareDiagram D.1.1 D.1.2 D.2.2 := by
  obtain ⟨pq, ⟨D, hD⟩, n⟩ := D
  have : D = emptyDiagram pq.1 pq.2 :=
    JacobiDiagram.ext (by simpa [emptyDiagram] using h)
      (funext fun e => (D.pair_eq_self e).2 (by simp [show D.ends = ∅ from h]))
  subst this
  rfl

/-! ### Linear functionals on the space of diagrams -/

section Functional

variable {X : TangleSkeleton} {Y R : Type*} [CommRing R]

/-- Renaming keeps the half-edges: `σ e` is in `D'` exactly when `e` is in `D`. -/
theorem mem_ends_iff_of_isRelabel {σ : Equiv.Perm (HalfEdge X Y)} {D D' : JacobiDiagram X Y}
    (h : D.IsRelabel σ D') (e : HalfEdge X Y) : σ e ∈ D'.ends ↔ e ∈ D.ends := by
  rw [← not_iff_not, ← D'.pair_eq_self, ← D.pair_eq_self, h, σ.apply_eq_iff_eq]

/-- A half-edge joined to another one is in use. -/
theorem mem_ends_of_pair_eq {D : JacobiDiagram X Y} {e e' : HalfEdge X Y} (h : D.pair e = e')
    (hne : e' ≠ e) : e ∈ D.ends := by
  by_contra hn
  exact hne (h.symm.trans ((D.pair_eq_self e).2 hn))

/-- A function on Jacobi diagrams respects the relations if it respects isomorphism and
antisymmetry and vanishes on every diagram with two trivalent vertices or a foot on the skeleton. -/
theorem linearCombination_relator (φ : JacobiDiagram X Y → R)
    (hiso : ∀ D D', D.IsIso D' → φ D = φ D') (has : ∀ D D', D.IsAS D' → φ D + φ D' = 0)
    (hfoot : ∀ D j t, HalfEdge.foot j t ∈ D.ends → φ D = 0)
    (hinner : ∀ D u w, u ≠ w → HalfEdge.inner u 0 ∈ D.ends → HalfEdge.inner w 0 ∈ D.ends → φ D = 0)
    {r : JacobiDiagram X Y →₀ R} (hr : JacobiDiagram.Relator R true r) :
    Finsupp.linearCombination R φ r = 0 := by
  cases hr with
  | iso h => simp [hiso _ _ h]
  | as _ h => simpa using has _ _ h
  | @ihx D₁ D₂ D₃ _ h =>
    obtain ⟨u, w, huw, hp, h12, h23⟩ := h
    have hu : HalfEdge.inner u 0 ∈ D₁.ends :=
      mem_ends_of_pair_eq hp fun h => huw (HalfEdge.inner.inj h).1.symm
    have hw : HalfEdge.inner w 0 ∈ D₁.ends :=
      mem_ends_of_pair_eq (by rw [← hp, D₁.pair_pair]) fun h => huw (HalfEdge.inner.inj h).1
    have hu2 := (mem_ends_iff_of_isRelabel h12 _).2 hu
    have hw2 := (mem_ends_iff_of_isRelabel h12 _).2 hw
    simp only [Equiv.Perm.mul_apply] at hu2 hw2
    simp [Equiv.swap_apply_of_ne_of_ne] at hu2 hw2
    have hu3 := (mem_ends_iff_of_isRelabel h23 _).2 hu2
    have hw3 := (mem_ends_iff_of_isRelabel h23 _).2 hw2
    simp [Equiv.swap_apply_of_ne_of_ne] at hu3 hw3
    simp [hinner _ u w huw hu hw, hinner _ u w huw hu2 hw2, hinner _ u w huw hu3 hw3]
  | @stu S T U h =>
    obtain ⟨v, j, t, t', htt, hS, -, hTU, hT⟩ := h
    have hS' : S.pair (.foot j t) = .inner v 0 := by rw [← hS, S.pair_pair]
    have hTt : HalfEdge.foot j t ∈ T.ends := by
      by_contra hn
      revert hn
      rw [← T.pair_eq_self, hT, if_pos rfl, imp_false]
      split_ifs
      · simpa using htt.ne'
      · intro h
        have := congrArg S.pair h
        rw [S.pair_pair, hS'] at this
        simp at this
    have hUt := (mem_ends_iff_of_isRelabel hTU _).2 hTt
    simp only [Equiv.swap_apply_left] at hUt
    simp [hfoot _ _ _ (mem_ends_of_pair_eq hS' (by simp)), hfoot _ _ _ hTt, hfoot _ _ _ hUt]

/-- A function on diagrams gives a linear functional on `𝒜ᵃ` if it respects the relations of Jacobi
diagrams and does not see the numbers of the directed circles. -/
def functional (φ : ∀ pq : ℕ × ℕ, ℕ → JacobiDiagram (.linesCircles pq.1 pq.2) (Bool × ℕ) → R)
    (hr : ∀ pq n r, JacobiDiagram.Relator R true r → Finsupp.linearCombination R (φ pq n) r = 0)
    (hc : ∀ pq n (π : Equiv.Perm (Fin pq.2)) D,
      φ pq n (D.mapComponents (π.sumCongr (Equiv.refl (Fin pq.1)))) = φ pq n D) :
    LieAlgebraicDiagramSpace R →ₗ[R] R :=
  Submodule.liftQ _ (Finsupp.linearCombination R fun D => φ D.1 D.2.2 D.2.1.1) <| by
    rw [Submodule.span_le]
    intro r h
    cases h with
    | diagram n s hs =>
      have := hr _ n _ hs
      rw [Finsupp.linearCombination_mapDomain] at this
      rw [SetLike.mem_coe, LinearMap.mem_ker, Finsupp.linearCombination_mapDomain]
      exact this
    | circles n π h => simp [h, hc]

/-- Every half-edge of `D` is a free dashed end whose label satisfies `p`. -/
def AllEnds (p : Y → Prop) (D : JacobiDiagram X Y) : Prop :=
  ∀ e ∈ D.ends, ∃ y n, p y ∧ e = .leg y n

theorem AllEnds.of_isIso {p : Y → Prop} {D D' : JacobiDiagram X Y} (h : D.IsIso D')
    (hD : AllEnds p D) : AllEnds p D' := fun e he => by
  obtain ⟨σ, hσ, -, hl, -⟩ := h
  obtain ⟨e, rfl⟩ := σ.surjective e
  obtain ⟨y, n, hy, rfl⟩ := hD e ((mem_ends_iff_of_isRelabel hσ e).1 he)
  obtain ⟨m, hm⟩ := hl y n
  exact ⟨y, m, hy, hm⟩

theorem allEnds_mapComponents {p : Y → Prop} {D : JacobiDiagram X Y}
    (ψ : Fin X.circles ⊕ Fin X.arcs ≃ Fin X.circles ⊕ Fin X.arcs) :
    AllEnds p (D.mapComponents ψ) ↔ AllEnds p D := by
  simp only [AllEnds, JacobiDiagram.mapComponents, Finset.mem_map_equiv]
  refine ⟨fun h e he => ?_, fun h e he => ?_⟩
  · obtain ⟨y, n, hy, hn⟩ := h (HalfEdge.mapComponents ψ e) (by simpa using he)
    exact ⟨y, n, hy, (HalfEdge.mapComponents ψ).injective hn⟩
  · obtain ⟨y, n, hy, hn⟩ := h _ he
    exact ⟨y, n, hy, (Equiv.symm_apply_eq _).1 hn⟩

open Classical in
/-- The functional with the value `w` on the diagrams all of whose half-edges are free dashed ends
with a mark satisfying `p`, and `0` on the others. -/
def endsFunctional (p : Bool × ℕ → Prop) (w : ℕ × ℕ → ℕ → R) :
    LieAlgebraicDiagramSpace R →ₗ[R] R :=
  functional (fun pq n D => if AllEnds p D then w pq n else 0)
    (fun pq n r => linearCombination_relator _
      (fun D D' h => by
        have : AllEnds p D ↔ AllEnds p D' :=
          ⟨.of_isIso h, .of_isIso ((JacobiDiagram.isoSetoid _ _).symm h)⟩
        simp only [this])
      (fun D D' ⟨v, hv, hσ⟩ => by
        have h1 : ¬ AllEnds p D := fun h => by
          obtain ⟨_, _, -, h⟩ := h _ hv
          cases h
        have h2 : ¬ AllEnds p D' := fun h => by
          obtain ⟨_, _, -, h⟩ := h _ ((mem_ends_iff_of_isRelabel hσ _).2 hv)
          simp [Equiv.swap_apply_of_ne_of_ne] at h
        simp only [h1, h2, if_false, add_zero])
      (fun D j t hj => if_neg fun h => by
        obtain ⟨_, _, -, h⟩ := h _ hj
        cases h)
      fun D u w _ hu _ => if_neg fun h => by
        obtain ⟨_, _, -, h⟩ := h _ hu
        cases h)
    fun _ _ _ _ => if_congr (allEnds_mapComponents _) rfl rfl

/-- `D` has one trivalent vertex, no foot on the skeleton, and the ends of the three edges at the
vertex are marked `𝔤*` and numbered `0`, `1`, `2` in the cyclic order (`ε = 1`) or against it
(`ε = -1`). -/
def IsTripod (ε : Fin 3) (D : JacobiDiagram X (Bool × ℕ)) : Prop :=
  ∃ v r, (∀ e ∈ D.ends, (∃ k, e = .inner v k) ∨ ∃ y n, e = .leg y n) ∧
    ∀ k : Fin 3, ∃ n, D.pair (.inner v (ε * k + r)) = .leg (true, k) n

theorem IsTripod.of_isIso {ε : Fin 3} {D D' : JacobiDiagram X (Bool × ℕ)} (h : D.IsIso D')
    (hD : IsTripod ε D) : IsTripod ε D' := by
  obtain ⟨σ, hσ, hv, hl, -⟩ := h
  obtain ⟨v, r, he, hk⟩ := hD
  obtain ⟨w, s, hw⟩ := hv v
  refine ⟨w, r + s, fun e he' => ?_, fun k => ?_⟩
  · obtain ⟨e, rfl⟩ := σ.surjective e
    rcases he e ((mem_ends_iff_of_isRelabel hσ e).1 he') with ⟨k, rfl⟩ | ⟨y, n, rfl⟩
    · exact .inl ⟨_, hw k⟩
    · exact .inr ⟨y, hl y n⟩
  · obtain ⟨n, hn⟩ := hk k
    obtain ⟨m, hm⟩ := hl (true, k) n
    exact ⟨m, by rw [← add_assoc, ← hw, hσ, hn, hm]⟩

theorem isAS_symm {D D' : JacobiDiagram X Y} (h : D.IsAS D') : D'.IsAS D := by
  classical
  obtain ⟨v, hv, hσ⟩ := h
  have h0 := (mem_ends_iff_of_isRelabel hσ _).2 hv
  rw [Equiv.swap_apply_of_ne_of_ne (by simp) (by simp)] at h0
  exact ⟨v, h0, fun e => by
    have := hσ (Equiv.swap (.inner v 1) (.inner v 2) e)
    rw [Equiv.swap_apply_self] at this
    rw [this, Equiv.swap_apply_self]⟩

/-- Antisymmetry turns the half-edges round at one trivalent vertex. -/
theorem exists_perm_of_isAS {D D' : JacobiDiagram X Y} (h : D.IsAS D') :
    ∃ v σ, HalfEdge.inner v 0 ∈ D.ends ∧ D.IsRelabel σ D' ∧
      (∀ k, σ (.inner v k) = .inner v (-k)) ∧ ∀ y n, σ (.leg y n) = .leg y n := by
  classical
  obtain ⟨v, hv, hσ⟩ := h
  refine ⟨v, _, hv, hσ, fun k => ?_, fun y n => Equiv.swap_apply_of_ne_of_ne (by simp) (by simp)⟩
  fin_cases k
  · exact Equiv.swap_apply_of_ne_of_ne (by simp) (by simp)
  · exact Equiv.swap_apply_left _ _
  · exact Equiv.swap_apply_right _ _

theorem IsTripod.of_isAS {ε : Fin 3} {D D' : JacobiDiagram X (Bool × ℕ)} (h : D.IsAS D')
    (hD : IsTripod ε D) : IsTripod (-ε) D' := by
  obtain ⟨w, σ, hw, hσ, hs, hl⟩ := exists_perm_of_isAS h
  obtain ⟨v, r, he, hk⟩ := hD
  obtain rfl : w = v := by
    rcases he _ hw with ⟨k, hk⟩ | ⟨y, n, h⟩
    · exact (HalfEdge.inner.inj hk).1
    · cases h
  refine ⟨w, -r, fun e he' => ?_, fun k => ?_⟩
  · obtain ⟨e, rfl⟩ := σ.surjective e
    rcases he e ((mem_ends_iff_of_isRelabel hσ e).1 he') with ⟨k, rfl⟩ | ⟨y, n, rfl⟩
    · exact .inl ⟨_, hs k⟩
    · exact .inr ⟨y, n, hl y n⟩
  · obtain ⟨n, hn⟩ := hk k
    exact ⟨n, by rw [neg_mul, ← neg_add, ← hs, hσ, hn, hl]⟩

theorem isTripod_mapComponents {ε : Fin 3} {D : JacobiDiagram X (Bool × ℕ)}
    (ψ : Fin X.circles ⊕ Fin X.arcs ≃ Fin X.circles ⊕ Fin X.arcs) :
    IsTripod ε (D.mapComponents ψ) ↔ IsTripod ε D := by
  simp only [IsTripod, JacobiDiagram.mapComponents, Finset.mem_map_equiv]
  refine exists_congr fun v => exists_congr fun r => and_congr ⟨fun h e he => ?_, fun h e he => ?_⟩
    (forall_congr' fun k => exists_congr fun n => (Equiv.eq_symm_apply _).symm)
  · rcases h (HalfEdge.mapComponents ψ e) (by simpa using he) with ⟨k, hk⟩ | ⟨y, n, hn⟩
    · exact .inl ⟨k, (HalfEdge.mapComponents ψ).injective hk⟩
    · exact .inr ⟨y, n, (HalfEdge.mapComponents ψ).injective hn⟩
  · rcases h _ he with ⟨k, hk⟩ | ⟨y, n, hn⟩
    · exact .inl ⟨k, (Equiv.symm_apply_eq _).1 hk⟩
    · exact .inr ⟨y, n, (Equiv.symm_apply_eq _).1 hn⟩

variable (R) in
open Classical in
/-- The functional with the value `1` on the tripods numbered in the cyclic order, `-1` on those
numbered against it, and `0` on all other diagrams. -/
def tripodFunctional : LieAlgebraicDiagramSpace R →ₗ[R] R :=
  functional (fun _ _ D => (if IsTripod 1 D then 1 else 0) - if IsTripod (-1) D then 1 else 0)
    (fun pq n r => linearCombination_relator _
      (fun D D' h => by
        have : ∀ ε, IsTripod ε D ↔ IsTripod ε D' := fun ε =>
          ⟨.of_isIso h, .of_isIso ((JacobiDiagram.isoSetoid _ _).symm h)⟩
        simp only [this])
      (fun D D' h => by
        have h1 : IsTripod 1 D ↔ IsTripod (-1) D' := ⟨.of_isAS h, .of_isAS (isAS_symm h)⟩
        have h2 : IsTripod (-1) D ↔ IsTripod 1 D' := ⟨.of_isAS h, .of_isAS (isAS_symm h)⟩
        simp only [h1, h2, sub_add_sub_cancel, sub_self])
      (fun D j t hj => by
        have : ∀ ε, ¬ IsTripod ε D := fun ε ⟨v, r, he, _⟩ => by
          rcases he _ hj with ⟨_, h⟩ | ⟨_, _, h⟩ <;> cases h
        simp only [this, if_false, sub_self])
      fun D u w huw hu hw => by
        have : ∀ ε, ¬ IsTripod ε D := fun ε ⟨v, r, he, _⟩ => huw <| by
          rcases he _ hu with ⟨_, h⟩ | ⟨_, _, h⟩ <;> cases h
          rcases he _ hw with ⟨_, h⟩ | ⟨_, _, h⟩ <;> cases h
          rfl
        simp only [this, if_false, sub_self])
    fun _ _ _ _ => congrArg₂ _ (if_congr (isTripod_mapComponents _) rfl rfl)
      (if_congr (isTripod_mapComponents _) rfl rfl)

end Functional

section Space

variable (R : Type*) [CommRing R]

/-- The class of a diagram in `𝒜ᵃ`. -/
abbrev cls (D : LieAlgebraicDiagram) : LieAlgebraicDiagramSpace R :=
  Submodule.Quotient.mk (Finsupp.single D 1)

/-- Antisymmetry holds in `𝒜ᵃ`, on every skeleton. -/
theorem cls_add_cls_of_isAS {pq : ℕ × ℕ} (n : ℕ) {D D' : {D : JacobiDiagram
    (.linesCircles pq.1 pq.2) (Bool × ℕ) // D.HasDistinctEnds}} (h : D.1.IsAS D'.1) :
    cls R ⟨pq, D, n⟩ + cls R ⟨pq, D', n⟩ = 0 := by
  refine (Submodule.Quotient.mk_eq_zero _).2 (Submodule.subset_span ?_)
  have := LieAlgebraicDiagram.Relator.diagram (R := R) n (.single D 1 + .single D' 1) (by
    simpa only [Finsupp.mapDomain_add, Finsupp.mapDomain_single] using .as rfl h)
  simpa only [Set.mem_ofPred_eq, Finsupp.mapDomain_add, Finsupp.mapDomain_single] using this

/-- STU holds in `𝒜ᵃ`, on every skeleton: `S = T - U`. -/
theorem cls_eq_sub_of_isSTU {pq : ℕ × ℕ} (n : ℕ) {S T U : {D : JacobiDiagram
    (.linesCircles pq.1 pq.2) (Bool × ℕ) // D.HasDistinctEnds}} (h : S.1.IsSTU T.1 U.1) :
    cls R ⟨pq, S, n⟩ = cls R ⟨pq, T, n⟩ - cls R ⟨pq, U, n⟩ := by
  rw [← sub_eq_zero, ← sub_add]
  refine (Submodule.Quotient.mk_eq_zero _).2 (Submodule.subset_span ?_)
  have := LieAlgebraicDiagram.Relator.diagram (R := R) n (.single S 1 - .single T 1 + .single U 1)
    (by simpa only [Finsupp.mapDomain_add, Finsupp.mapDomain_sub, Finsupp.mapDomain_single]
      using .stu h)
  simpa only [Set.mem_ofPred_eq, Finsupp.mapDomain_add, Finsupp.mapDomain_sub,
    Finsupp.mapDomain_single] using this

/-- The numbers of the directed circles do not matter in `𝒜ᵃ`. -/
theorem cls_eq_of_mapComponents {pq : ℕ × ℕ} (n : ℕ) (π : Equiv.Perm (Fin pq.2))
    {D D' : {D : JacobiDiagram (.linesCircles pq.1 pq.2) (Bool × ℕ) // D.HasDistinctEnds}}
    (h : D'.1 = D.1.mapComponents (π.sumCongr (Equiv.refl (Fin pq.1)))) :
    cls R ⟨pq, D, n⟩ = cls R ⟨pq, D', n⟩ :=
  (Submodule.Quotient.eq _).2 (Submodule.subset_span (.circles n π h))

variable {R} in
theorem endsFunctional_of {p : Bool × ℕ → Prop} (w : ℕ × ℕ → ℕ → R) {D : LieAlgebraicDiagram}
    (h : AllEnds p D.2.1.1) : endsFunctional p w (cls R D) = w D.1 D.2.2 :=
  (Finsupp.linearCombination_single ..).trans ((one_smul ..).trans (if_pos h))

variable {R} in
theorem endsFunctional_of_not {p : Bool × ℕ → Prop} (w : ℕ × ℕ → ℕ → R)
    {D : LieAlgebraicDiagram} (h : ¬ AllEnds p D.2.1.1) : endsFunctional p w (cls R D) = 0 :=
  (Finsupp.linearCombination_single ..).trans ((one_smul ..).trans (if_neg h))

theorem allEnds_emptyDiagram (p k : ℕ) :
    AllEnds (fun _ : Bool × ℕ => False) (emptyDiagram p k) :=
  fun _ h => absurd h (Finset.notMem_empty _)

theorem allEnds_strut {Y : Type*} [DecidableEq Y] {p : Y → Prop} {y y' : Y} :
    AllEnds p (strut y y') ↔ p y ∧ p y' := by
  simp [AllEnds, strut]

/-- The diagrams without half-edges are not zero in `𝒜ᵃ`. -/
theorem cls_bareDiagram_ne_zero [Nontrivial R] (p k n : ℕ) : cls R (bareDiagram p k n) ≠ 0 := by
  intro h
  have := endsFunctional_of (D := bareDiagram p k n) (fun _ _ => (1 : R)) (allEnds_emptyDiagram p k)
  rw [h, map_zero] at this
  exact zero_ne_one this

/-- No relation mixes skeleta or removes a dashed circle: the diagrams without half-edges are
different in `𝒜ᵃ`. -/
theorem cls_bareDiagram_injective [Nontrivial R] {p k n p' k' n' : ℕ}
    (h : cls R (bareDiagram p k n) = cls R (bareDiagram p' k' n')) : p = p' ∧ k = k' ∧ n = n' := by
  let w : ℕ × ℕ → ℕ → R := fun pq m => if pq.1 = p ∧ pq.2 = k ∧ m = n then 1 else 0
  have h1 := endsFunctional_of (D := bareDiagram p k n) w (allEnds_emptyDiagram p k)
  have h2 := endsFunctional_of (D := bareDiagram p' k' n') w (allEnds_emptyDiagram p' k')
  rw [h, h2] at h1
  by_contra hn
  exact zero_ne_one ((if_neg fun ⟨h1, h2, h3⟩ => hn ⟨h1.symm, h2.symm, h3.symm⟩).symm.trans
    (h1.trans (if_pos ⟨rfl, rfl, rfl⟩)))

/-- The strut with both ends marked `𝔤*` (the graph of `t`) and the strut with both ends marked `𝔤`
(the graph of `t⁻¹`) are different in `𝒜ᵃ`. -/
theorem cls_strutDiagram_ne [Nontrivial R] {a b c d : ℕ} (h : (true, a) ≠ (true, b))
    (h' : (false, c) ≠ (false, d)) :
    cls R (strutDiagram _ _ h) ≠ cls R (strutDiagram _ _ h') := by
  intro heq
  have h1 := endsFunctional_of (p := fun y => y.1 = true) (D := strutDiagram _ _ h)
    (fun _ _ => (1 : R)) (allEnds_strut.2 ⟨rfl, rfl⟩)
  have h2 := endsFunctional_of_not (p := fun y => y.1 = true) (D := strutDiagram _ _ h')
    (fun _ _ => (1 : R)) fun h => by simpa using allEnds_strut.1 h
  exact zero_ne_one (h2.symm.trans ((congrArg _ heq.symm).trans h1))

/-- The graph of the bracket: one oriented vertex and three free ends, marked `𝔤*` and numbered `0`,
`1`, `2` in the cyclic order. -/
def tripod : JacobiDiagram (.linesCircles 0 0) (Bool × ℕ) :=
  (JacobiDiagram.tripod (fun k : Fin 3 => (true, (k : ℕ)))).mapComponents
    (Equiv.refl (Fin 0 ⊕ Fin 0))

theorem tripod_hasDistinctEnds : tripod.HasDistinctEnds := by
  have : ∀ y n, HalfEdge.leg y n ∈ tripod.ends → y = (true, n) := fun y n h => by
    have h := Finset.mem_map_equiv.1 h
    change HalfEdge.leg y n ∈ _ at h
    simp only [JacobiDiagram.tripod, Finset.mem_insert, Finset.mem_singleton, reduceCtorEq,
      HalfEdge.leg.injEq, false_or] at h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
  exact fun y n n' h h' => congrArg Prod.snd ((this _ _ h).symm.trans (this _ _ h'))

/-- The graph of the bracket is not zero in `𝒜ᵃ`, like the tensor `f` that belongs to it: its three
ends are told apart, so antisymmetry does not identify it with its negative. -/
theorem cls_tripod_ne_zero [Nontrivial R] :
    cls R ⟨(0, 0), ⟨tripod, tripod_hasDistinctEnds⟩, 0⟩ ≠ 0 := by
  have hp : ∀ k : Fin 3, tripod.pair (.inner 0 k) = .leg (true, k) k := fun _ => rfl
  have h1 : IsTripod 1 tripod := by
    refine ⟨0, 0, fun e he => ?_, fun k => ⟨k, by rw [one_mul, add_zero, hp]⟩⟩
    have he := Finset.mem_map_equiv.1 he
    rcases e with ⟨v, k⟩ | ⟨y, n⟩ | ⟨j, -⟩
    · left
      change HalfEdge.inner v k ∈ _ at he
      simp only [JacobiDiagram.tripod, Finset.mem_insert, Finset.mem_singleton, reduceCtorEq,
        HalfEdge.inner.injEq, or_false] at he
      rcases he with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> exact ⟨k, rfl⟩
    · exact .inr ⟨y, n, rfl⟩
    · exact j.elim Fin.elim0 Fin.elim0
  have h2 : ¬ IsTripod (-1) tripod := fun ⟨v, r, _, h⟩ => by
    obtain rfl : v = 0 := by
      by_contra hv
      obtain ⟨v, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hv
      obtain ⟨n, hn⟩ := h 0
      cases hn
    have hk : ∀ k : Fin 3, -1 * k + r = k := fun k => by
      obtain ⟨n, hn⟩ := h k
      rw [hp] at hn
      exact Fin.ext (congrArg Prod.snd (HalfEdge.leg.inj hn).1)
    clear h
    revert r
    decide
  have h3 : tripodFunctional R (cls R ⟨(0, 0), ⟨tripod, tripod_hasDistinctEnds⟩, 0⟩) = 1 :=
    (Finsupp.linearCombination_single ..).trans <| (one_smul ..).trans <|
      (congrArg₂ (· - ·) (if_pos h1) (if_neg h2)).trans (sub_zero 1)
  exact fun h => zero_ne_one (((congrArg _ h).trans (map_zero _)).symm.trans h3)

end Space

/-! ### The tensors of the diagrams -/

/-- On a line with feet at `0 < 1` the word is `x₁ x₀`: the first foot acts first. -/
theorem componentWord_arcChord {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L]
    (x : HalfEdge (.linesCircles 1 0) Unit → L) :
    arcChord.componentWord (K := K) x arc0 =
      UniversalEnvelopingAlgebra.ι K (x (.foot arc0 1)) *
        UniversalEnvelopingAlgebra.ι K (x (.foot arc0 0)) := by
  have hs : ∀ s : Finset ℕ, s = {0, 1} → s.sort = [0, 1] := by
    rintro _ rfl
    rw [Finset.sort_insert (fun a b : ℕ => a ≤ b) (s := {1}) (a := 0) (by simp) (by simp)]
    simp [Finset.sort_singleton]
  rw [JacobiDiagram.componentWord, hs]
  · simp
  · decide

section Tensor

variable {K L ι : Type*} [Field K] [LieRing L] [LieAlgebra K L] [Fintype ι] [DecidableEq ι]
  (B : LinearMap.BilinForm K L) (hB : B.IsLieMetric) (b : Module.Basis ι K L)
  (V : Type*) [AddCommGroup V] [Module K V] [LieRingModule L V] [LieModule K L V]

/-- `k` circles and `p` bare lines: `T = (dim V)^k • (1 ⊗ id^{⊗p})`. -/
theorem lieRepTensor_emptyDiagram [FiniteDimensional K V] (p k : ℕ) :
    JacobiDiagram.lieRepTensor B hB b V (emptyDiagram (Y := Unit) p k) =
      (Module.finrank K V : K) ^ k • (PiTensorProduct.tprod K (fun _ => 0) ⊗ₜ
        PiTensorProduct.tprod K (fun _ => (1 : Module.End K V))) := by
  have : IsEmpty (emptyDiagram (Y := Unit) p k).ends := ⟨fun h => by simpa [emptyDiagram] using h.2⟩
  rw [JacobiDiagram.lieRepTensor, JacobiDiagram.graphicalTensor, Fintype.sum_unique]
  dsimp only
  refine congrArg₂ (· • ·) ?_ (congrArg₂ (· ⊗ₜ[K] ·) (congrArg _ ?_) (congrArg _ ?_))
  · simp [emptyDiagram, JacobiDiagram.componentWord, LieModule.traceFunctional,
      Finset.eraseNone_empty, LinearMap.trace_one]
  · funext h
    exact absurd h.2 (by simp [emptyDiagram])
  · funext a
    simp [emptyDiagram, JacobiDiagram.componentWord, Finset.eraseNone_empty]

/-- The strut is `t⁻¹`: for `t = 2xy` on `ℚ`, `T(strut) = ½ (1 ⊗ 1)`. -/
theorem lieRepTensor_strut :
    JacobiDiagram.lieRepTensor twiceMul twiceMul_isLieMetric (Module.Basis.singleton Unit ℚ) ℚ
      (strut () ()) = (1 / 2 : ℚ) • (PiTensorProduct.tprod ℚ (fun _ => (1 : ℚ)) ⊗ₜ
        PiTensorProduct.tprod ℚ (fun _ => (1 : Module.End ℚ ℚ))) := by
  have htw : ∀ x y : ℚ, twiceMul x y = 2 * (x * y) := fun x y => by simp [twiceMul]
  have hd : twiceMul.dualBasis twiceMul_isLieMetric.nondegenerate
      (Module.Basis.singleton Unit ℚ) () = 1 / 2 := by
    have := twiceMul.apply_dualBasis_left twiceMul_isLieMetric.nondegenerate
      (Module.Basis.singleton Unit ℚ) () ()
    rw [htw, Module.Basis.singleton_apply, if_pos rfl] at this
    linarith
  have hδ : (Module.Basis.singleton Unit ℚ).equiv (twiceMul.dualBasis
      twiceMul_isLieMetric.nondegenerate (Module.Basis.singleton Unit ℚ)) (Equiv.refl Unit) 1 =
        1 / 2 := by
    conv_lhs => rw [← Module.Basis.singleton_apply Unit ℚ ()]
    rw [Module.Basis.equiv_apply, Equiv.refl_apply, hd]
  have he : (strut () ()).ends.image (fun h => s(h, (strut () ()).pair h)) =
      {s(.leg () 0, .leg () 1)} := by decide
  have hv : (strut () ()).ends.filter (·.isInner) = ∅ := by decide
  rw [JacobiDiagram.lieRepTensor, JacobiDiagram.graphicalTensor, Fintype.sum_unique]
  dsimp only
  refine congrArg₂ (· • ·) ?_ (congrArg₂ (· ⊗ₜ[ℚ] ·) (congrArg _ ?_) (congrArg _ ?_))
  · rw [he, hv]
    norm_num [strut, hδ, htw, JacobiDiagram.HalfEdge.isInner]
  · funext h
    simp
  · funext a
    exact a.elim0

/-- A virtual representation with one copy of `V` colours like `V`: `T_{[V]} = T_{𝔤,V}`. -/
theorem virtualTensor_single {Y : Type*} [DecidableEq Y] {p q : ℕ} (c : Fin q)
    (D : JacobiDiagram (.linesCircles p q) Y) :
    JacobiDiagram.virtualTensor B hB b V (fun _ : Unit => V) (Finsupp.single () 1) c D =
      JacobiDiagram.lieRepTensor B hB b V D := by
  have h : LieModule.virtualTraceFunctional K L (fun _ : Unit => V) (Finsupp.single () 1) =
      LieModule.traceFunctional K L V := by
    simp [LieModule.virtualTraceFunctional]
  rw [JacobiDiagram.virtualTensor, JacobiDiagram.lieRepTensor, h]
  congr 1
  funext c'
  simp [Function.update_apply]

/-- The zero virtual representation on the distinguished circle gives `T_0(D) = 0`. -/
theorem virtualTensor_zero {κ Y : Type*} [DecidableEq Y] (W : κ → Type*)
    [∀ k, AddCommGroup (W k)] [∀ k, Module K (W k)] [∀ k, LieRingModule L (W k)]
    [∀ k, LieModule K L (W k)] {p q : ℕ} (c : Fin q) (D : JacobiDiagram (.linesCircles p q) Y) :
    JacobiDiagram.virtualTensor B hB b V W 0 c D = 0 := by
  rw [JacobiDiagram.virtualTensor, JacobiDiagram.graphicalTensor]
  refine Finset.sum_eq_zero fun f _ => ?_
  dsimp only
  rw [Finset.prod_eq_zero (Finset.mem_univ c), mul_zero]
  · exact zero_smul K _
  · simp [LieModule.virtualTraceFunctional]

/-- The auxiliary `graphicalTensor` is not the printed `T_{𝔤,R}`: at the zero functional every
diagram with a circle gives `0` (a bare circle too, where the print has `T(○) = dim R`). -/
theorem graphicalTensor_zero_functional {Y : Type*} [DecidableEq Y] {p q : ℕ}
    (D : JacobiDiagram (.linesCircles p (q + 1)) Y) :
    JacobiDiagram.graphicalTensor B hB b V (fun _ => 0) D = 0 := by
  rw [JacobiDiagram.graphicalTensor]
  refine Finset.sum_eq_zero fun f _ => ?_
  dsimp only
  rw [Finset.prod_eq_zero (Finset.mem_univ 0) (LinearMap.zero_apply _), mul_zero]
  exact zero_smul K _

/-- Outside the print's regime (`R` finite-dimensional) a circle is Mathlib's junk trace: for `V`
not finite-dimensional every diagram with a circle has `T = 0`. -/
theorem lieRepTensor_of_not_finiteDimensional {Y : Type*} [DecidableEq Y] {p q : ℕ}
    (hV : ¬ FiniteDimensional K V) (D : JacobiDiagram (.linesCircles p (q + 1)) Y) :
    JacobiDiagram.lieRepTensor B hB b V D = 0 := by
  have ht : LinearMap.trace K V = 0 := by
    classical
    rw [LinearMap.trace, dif_neg]
    rintro ⟨s, ⟨e⟩⟩
    exact hV (Module.Finite.of_basis e)
  rw [JacobiDiagram.lieRepTensor, JacobiDiagram.graphicalTensor]
  refine Finset.sum_eq_zero fun f _ => ?_
  dsimp only
  rw [Finset.prod_eq_zero (Finset.mem_univ 0), mul_zero]
  · exact zero_smul K _
  · rw [LieModule.traceFunctional, LinearMap.comp_apply, ht, LinearMap.zero_apply]

end Tensor

/-- The print contracts a bare circle in `R`: over `ℚ`, with `𝔤 = V = ℚ`, some metric and the
bare circle, `T(○) = 1 ⊗ 1`, that is `dim V = 1` (Example 2.9); not `0`. -/
theorem exists_lieRepTensor_bareCircle :
    ∃ (B : LinearMap.BilinForm ℚ ℚ) (hB : B.IsLieMetric)
      (D : JacobiDiagram (.linesCircles 0 1) Unit), D.ends = ∅ ∧
      JacobiDiagram.lieRepTensor B hB (Module.Basis.singleton Unit ℚ) ℚ D =
        PiTensorProduct.tprod ℚ (fun _ => (0 : ℚ)) ⊗ₜ
          PiTensorProduct.tprod ℚ (fun _ => (1 : Module.End ℚ ℚ)) := by
  refine ⟨twiceMul, twiceMul_isLieMetric, emptyDiagram 0 1, rfl, ?_⟩
  have : IsEmpty (emptyDiagram (Y := Unit) 0 1).ends := ⟨fun h => Finset.notMem_empty h.1 h.2⟩
  rw [JacobiDiagram.lieRepTensor, JacobiDiagram.graphicalTensor, Fintype.sum_unique]
  dsimp only
  refine (congrArg₂ (· • ·) ?_ (congrArg₂ (· ⊗ₜ[ℚ] ·) (congrArg _ ?_) (congrArg _ ?_))).trans
    (one_smul ℚ _)
  · simp only [emptyDiagram, Finset.image_empty, Finset.filter_empty, Finset.prod_empty,
      one_mul, Fin.prod_univ_one, JacobiDiagram.componentWord, Finset.eraseNone_empty,
      Finset.sort_empty, List.reverse_nil, List.map_nil, List.prod_nil,
      LieModule.traceFunctional, LinearMap.comp_apply, AlgHom.toLinearMap_apply, map_one,
      LinearMap.trace_one, Module.finrank_self, Nat.cast_one]
  · funext h
    exact absurd h.2 (Finset.notMem_empty _)
  · funext a
    exact a.elim0

/-- Multiplicities count: the virtual representation `n [V]` has functional `n tr_V`. -/
theorem virtualTraceFunctional_single (K L V : Type*) [Field K] [LieRing L] [LieAlgebra K L]
    [AddCommGroup V] [Module K V] [LieRingModule L V] [LieModule K L V] (n : ℤ) :
    LieModule.virtualTraceFunctional K L (fun _ : Unit => V) (Finsupp.single () n) =
      (n : K) • LieModule.traceFunctional K L V := by
  simp [LieModule.virtualTraceFunctional]

/-- The defining representation of `so(N)` acts by its matrices. -/
theorem toEnd_so {N : ℕ} {K : Type*} [Field K] (a : so (Fin N) K) :
    LieModule.toEnd K (so (Fin N) K) (Fin N → K) a = Matrix.toLin' (a : Matrix (Fin N) (Fin N) K) :=
  LinearMap.ext fun v => by simp [LieSubalgebra.coe_bracket_of_module]

/-- The trace metric (Mathlib's trace form of `K^N`) is the matrix trace `t(a, b) = tr(a b)`. -/
theorem traceMetric_apply {N : ℕ} {K : Type*} [Field K] (a b : so (Fin N) K) :
    traceMetric N K a b =
      Matrix.trace ((a : Matrix (Fin N) (Fin N) K) * (b : Matrix (Fin N) (Fin N) K)) := by
  rw [traceMetric, LieModule.traceForm_apply_apply, toEnd_so, toEnd_so, ← Matrix.toLin'_mul,
    Matrix.trace_toLin'_eq]

/-- `M_ij` has entry `1` at `(i, j)` and `-1` at `(j, i)`. -/
theorem rotationGenerator_apply {N : ℕ} {K : Type*} [Field K] {i j : Fin N} (h : i ≠ j) :
    (rotationGenerator N K i j : Matrix (Fin N) (Fin N) K) i j = 1 ∧
      (rotationGenerator N K i j : Matrix (Fin N) (Fin N) K) j i = -1 := by
  simp [rotationGenerator, h, h.symm]

/-- `t(M_ij, M_kl) = -2 δ_ik δ_jl` for `i < j`, `k < l` (Bar-Natan §6.3.1). -/
theorem traceMetric_rotationGenerator {N : ℕ} {K : Type*} [Field K] {i j k l : Fin N}
    (hij : i < j) (hkl : k < l) :
    traceMetric N K (rotationGenerator N K i j) (rotationGenerator N K k l) =
      if i = k ∧ j = l then -2 else 0 := by
  have hne : ¬(i = l ∧ j = k) := by rintro ⟨rfl, rfl⟩; exact lt_asymm hij hkl
  have hne' : ¬(j = k ∧ i = l) := fun h => hne ⟨h.2, h.1⟩
  by_cases h : i = k ∧ j = l
  · obtain ⟨rfl, rfl⟩ := h
    rw [traceMetric_apply]
    norm_num [rotationGenerator, mul_sub, Matrix.trace_mul_single,
      Matrix.single_apply, hij.ne, hij.ne']
  · have h' : ¬(j = l ∧ i = k) := fun h'' => h ⟨h''.2, h''.1⟩
    rw [traceMetric_apply]
    simp [rotationGenerator, mul_sub, Matrix.trace_mul_single, h, h', hne, hne']

/-- The trace metric on `so(N)` is non-degenerate when `2 ≠ 0`. -/
theorem traceMetric_nondegenerate (N : ℕ) (K : Type*) [Field K] (h2 : (2 : K) ≠ 0) :
    (traceMetric N K).Nondegenerate := by
  have key : ∀ a : so (Fin N) K, (∀ b, traceMetric N K a b = 0) → a = 0 := by
    intro a ha
    have hs : ∀ i j, (a : Matrix (Fin N) (Fin N) K) j i = -(a : Matrix (Fin N) (Fin N) K) i j := by
      intro i j
      simpa using congrFun (congrFun ((mem_so (Fin N) K _).1 a.2) i) j
    apply Subtype.ext
    ext i j
    have h := ha (rotationGenerator N K j i)
    rw [traceMetric_apply] at h
    simp [rotationGenerator, mul_sub, Matrix.trace_mul_single] at h
    have h' : (2 : K) * (a : Matrix (Fin N) (Fin N) K) i j = 0 := by
      linear_combination h + hs i j
    simpa [h2] using h'
  have hsym : ∀ a a' : so (Fin N) K, traceMetric N K a a' = traceMetric N K a' a :=
    LieModule.traceForm_comm K _ _
  exact ⟨key, fun b hb => key b fun a => by rw [hsym]; exact hb a⟩

/-- The trace metric `tr(a b)` on `so(N)` is a metric when `2 ≠ 0`. -/
theorem traceMetric_isLieMetric (N : ℕ) (K : Type*) [Field K] (h2 : (2 : K) ≠ 0) :
    (traceMetric N K).IsLieMetric where
  isSymm := ⟨LieModule.traceForm_comm K _ _⟩
  nondegenerate := traceMetric_nondegenerate N K h2
  lieInvariant := LieModule.traceForm_lieInvariant K _ _

/-- The trace metric on the simple Lie algebra `so(3)` over `ℚ`, a multiple of its Killing form.
See more: Bar-Natan, On the Vassiliev knot invariants, §6.3.1. -/
theorem so3_isLieMetric : (traceMetric 3 ℚ).IsLieMetric :=
  traceMetric_isLieMetric 3 ℚ two_ne_zero

/-- Contracting the basic tensor and taking the trace gives `dim so(N)`. -/
theorem trace_basicTensor (N : ℕ) (K : Type*) [Field K] (hB : (traceMetric N K).Nondegenerate) :
    LinearMap.trace K (Fin N → K)
        (TensorProduct.lift (LinearMap.mul K (Module.End K (Fin N → K))) (basicTensor N K hB)) =
      Module.finrank K (so (Fin N) K) := by
  have ht : ∀ a a' : so (Fin N) K, LinearMap.trace K (Fin N → K)
      (LieModule.toEnd K _ (Fin N → K) a * LieModule.toEnd K _ (Fin N → K) a') =
        traceMetric N K a a' := fun _ _ => rfl
  have hs : (traceMetric N K).IsSymm := ⟨LieModule.traceForm_comm K _ _⟩
  simp [basicTensor, LinearMap.BilinForm.casimirTensor, map_sum, ht,
    LinearMap.BilinForm.apply_dualBasis_right hB hs]

/-- If `traceForm 𝔤 V = c • t` and `dim 𝔤 ≠ 0` in `K`, then `κ_{t,V} = c`. -/
theorem traceFormRatio_eq {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L]
    [FiniteDimensional K L] (B : LinearMap.BilinForm K L) (hB : B.IsLieMetric) (V : Type*)
    [AddCommGroup V] [Module K V] [LieRingModule L V] [LieModule K L V] [FiniteDimensional K V]
    (c : K) (hc : LieModule.traceForm K L V = c • B) (hn : (Module.finrank K L : K) ≠ 0) :
    LieModule.traceFormRatio B hB V = c := by
  have h1 : ∀ x y : L, LinearMap.trace K V (LieModule.toEnd K L V x * LieModule.toEnd K L V y) =
      c * B x y := by
    intro x y
    have := LinearMap.congr_fun₂ hc x y
    rwa [LieModule.traceForm_apply_apply, LinearMap.smul_apply, LinearMap.smul_apply,
      smul_eq_mul, ← Module.End.mul_eq_comp] at this
  rw [LieModule.traceFormRatio, div_eq_iff hn, LieModule.casimirNumber, LieModule.casimirElement,
    LinearMap.BilinForm.casimirTensor, map_sum, map_sum]
  simp [h1, LinearMap.BilinForm.apply_dualBasis_right hB.nondegenerate hB.isSymm, mul_comm]

/-- `κ = 0` for the zero Lie algebra. -/
theorem traceFormRatio_of_finrank_eq_zero {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L]
    [FiniteDimensional K L] (B : LinearMap.BilinForm K L) (hB : B.IsLieMetric) (V : Type*)
    [AddCommGroup V] [Module K V] [LieRingModule L V] [LieModule K L V] [FiniteDimensional K V]
    (h : Module.finrank K L = 0) : LieModule.traceFormRatio B hB V = 0 := by
  simp [LieModule.traceFormRatio, h]

/-- `κ = 1` for `so(N)` (`N ≥ 2`), its defining representation `Λ₁` and the trace metric
(Bar-Natan §6.3.2). -/
theorem traceFormRatio_so (N : ℕ) (K : Type*) [Field K] [CharZero K] (hN : 2 ≤ N) :
    LieModule.traceFormRatio (traceMetric N K) (traceMetric_isLieMetric N K two_ne_zero)
      (Fin N → K) = 1 := by
  refine traceFormRatio_eq _ _ _ 1 (one_smul K _).symm (Nat.cast_ne_zero.2 ?_)
  refine (Module.finrank_pos_iff_exists_ne_zero.2 ⟨rotationGenerator N K ⟨0, by omega⟩
    ⟨1, by omega⟩, fun h => ?_⟩).ne'
  have := (rotationGenerator_apply (N := N) (K := K) (i := ⟨0, by omega⟩) (j := ⟨1, by omega⟩)
    (by simp)).1
  rw [h] at this
  simp at this

/-- `ψ̂^q 1 = 1`. -/
theorem adamsOperation_one (K L : Type*) [Field K] [LieRing L] [LieAlgebra K L] (q : ℕ) :
    LieAlgebra.adamsOperation K L q 1 = 1 := by
  induction q with
  | zero => simp [LieAlgebra.adamsOperation]
  | succ q ih => simp [LieAlgebra.adamsOperation, Algebra.TensorProduct.one_def, ih]

/-- `ψ̂^q x = q x` for `x ∈ 𝔤`: primitive elements are scaled by `q`. -/
theorem adamsOperation_ι (K L : Type*) [Field K] [LieRing L] [LieAlgebra K L] (q : ℕ) (x : L) :
    LieAlgebra.adamsOperation K L q (UniversalEnvelopingAlgebra.ι K x) =
      (q : K) • UniversalEnvelopingAlgebra.ι K x := by
  induction q with
  | zero => simp [LieAlgebra.adamsOperation]
  | succ q ih =>
    simp at ih
    simp [LieAlgebra.adamsOperation, ih, adamsOperation_one, add_smul, add_comm]

/-- Exercise 6.23 on one-dimensional characters: for `χ' = q χ`,
`lift χ ∘ ψ̂^q = lift χ'` (`ψ̄^q χ_λ = χ_{qλ}` under `φ`). -/
theorem lift_comp_adamsOperation (K L : Type*) [Field K] [LieRing L] [LieAlgebra K L] (q : ℕ)
    (χ χ' : L →ₗ⁅K⁆ K) (h : ∀ x, χ' x = q * χ x) :
    (UniversalEnvelopingAlgebra.lift K χ).toLinearMap ∘ₗ LieAlgebra.adamsOperation K L q =
      (UniversalEnvelopingAlgebra.lift K χ').toLinearMap := by
  induction q generalizing χ' with
  | zero =>
    have : χ' = 0 := by ext x; simp [h]
    subst this
    refine LinearMap.ext fun u => ?_
    simp [LieAlgebra.adamsOperation]
  | succ q ih =>
    let χq : L →ₗ⁅K⁆ K :=
      { (q : K) • χ.toLinearMap with
        map_lie' := fun {x y} => by simp [Ring.lie_def, mul_comm] }
    have hχq : ∀ x, χq x = q * χ x := fun _ => rfl
    have hq := ih χq hχq
    let g : UniversalEnvelopingAlgebra K L ⊗[K] UniversalEnvelopingAlgebra K L →ₐ[K] K :=
      Algebra.TensorProduct.lift (UniversalEnvelopingAlgebra.lift K χ)
        (UniversalEnvelopingAlgebra.lift K χq) fun _ _ => Commute.all _ _
    have hm : ∀ w, UniversalEnvelopingAlgebra.lift K χ (LinearMap.mul' K _
        (TensorProduct.map LinearMap.id (LieAlgebra.adamsOperation K L q) w)) = g w := by
      refine fun w => LinearMap.congr_fun (TensorProduct.ext' fun a b => ?_ :
        (UniversalEnvelopingAlgebra.lift K χ).toLinearMap ∘ₗ LinearMap.mul' K _ ∘ₗ
          TensorProduct.map LinearMap.id (LieAlgebra.adamsOperation K L q) = g.toLinearMap) w
      have := LinearMap.congr_fun hq b
      simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply] at this
      simp [g, this]
    refine LinearMap.ext fun u => ?_
    simp only [LieAlgebra.adamsOperation, LinearMap.comp_apply, AlgHom.toLinearMap_apply, hm]
    rw [← AlgHom.comp_apply]
    refine DFunLike.congr_fun ?_ u
    ext x
    simp [g, hχq, h]
    ring

end GraphicalSanity
