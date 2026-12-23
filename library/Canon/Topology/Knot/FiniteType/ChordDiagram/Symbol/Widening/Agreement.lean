import Canon.Topology.Knot.FiniteType.ChordDiagram.Symbol
import Canon.Topology.Knot.FiniteType.SingularKnot
import Canon.Lemmas.Manifold.CircleCompExp
import Mathlib.Algebra.Order.ToIntervalMod
import Mathlib.Analysis.Normed.Operator.Banach


noncomputable section

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

namespace ChordDiagramSymbolAgreement

open Set Real Filter Topology
open scoped ContDiff Manifold

def PrintedSymbol (K : SingularKnot) (C : ChordDiagram) : Prop :=
  K.doublePoints.Finite ∧ C.degree = K.doublePoints.ncard ∧
    ∃ (D : LinearChordDiagram) (θ : ℕ → ℝ), ChordDiagram.mk D = C ∧
      StrictMonoOn θ (Iio (2 * D.degree)) ∧ (∀ i < 2 * D.degree, θ i < θ 0 + 2 * π) ∧
      ∀ z w, (z ≠ w ∧ K.toFun z = K.toFun w ∧ K.toFun z ∈ K.doublePoints) ↔
        ∃ i < 2 * D.degree, z = Circle.exp (θ i) ∧ w = Circle.exp (θ (D.pair i))


theorem pair_lt (D : LinearChordDiagram) {i : ℕ} (hi : i < 2 * D.degree) :
    D.pair i < 2 * D.degree := by
  by_contra h
  exact absurd ((D.pair_eq_self i).1 (((D.pair_eq_self _).2 (not_lt.1 h)).symm.trans
    (D.pair_pair i))) (not_le.2 hi)

theorem pair_ne (D : LinearChordDiagram) {i : ℕ} (hi : i < 2 * D.degree) : D.pair i ≠ i :=
  (D.pair_eq_self i).not.2 (not_le.2 hi)

theorem le_of_strictMonoOn {n : ℕ} {θ : ℕ → ℝ} (hθ : StrictMonoOn θ (Iio n)) {i : ℕ}
    (hi : i < n) : θ 0 ≤ θ i :=
  hθ.monotoneOn (show 0 < n by omega) hi (Nat.zero_le i)

theorem eq_of_exp_eq_window {a x y : ℝ} (hx : a ≤ x) (hx' : x < a + 2 * π) (hy : a ≤ y)
    (hy' : y < a + 2 * π) (h : Circle.exp x = Circle.exp y) : x = y := by
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h
  have hπ := Real.pi_pos
  have h3 : (m : ℝ) < 1 := by nlinarith
  have h4 : (-1 : ℝ) < m := by nlinarith
  have h5 : m = 0 := by
    have : m < 1 := by exact_mod_cast h3
    have : -1 < m := by exact_mod_cast h4
    omega
  rw [h5, Int.cast_zero, zero_mul, add_zero] at hm
  exact hm

theorem eq_of_exp_eq {n : ℕ} {θ : ℕ → ℝ} (hθ : StrictMonoOn θ (Iio n))
    (h2π : ∀ i < n, θ i < θ 0 + 2 * π) {i j : ℕ} (hi : i < n) (hj : j < n)
    (h : Circle.exp (θ i) = Circle.exp (θ j)) : i = j :=
  hθ.injOn hi hj (eq_of_exp_eq_window (le_of_strictMonoOn hθ hi) (h2π i hi)
    (le_of_strictMonoOn hθ hj) (h2π j hj) h)

open Classical in
theorem card_image_exp {n : ℕ} {θ : ℕ → ℝ} (hθ : StrictMonoOn θ (Iio n))
    (h2π : ∀ i < n, θ i < θ 0 + 2 * π) :
    ((Finset.range n).image fun i => Circle.exp (θ i)).card = n := by
  classical
  rw [Finset.card_image_of_injOn, Finset.card_range]
  intro i hi j hj h
  exact eq_of_exp_eq hθ h2π (Finset.mem_range.1 hi) (Finset.mem_range.1 hj) h

theorem card_eq_two_mul {X : Type*} [DecidableEq X] (f : Circle → X) (A : Set X)
    (hA : ∀ p ∈ A, ∃ z w, z ≠ w ∧ f z = p ∧ f w = p)
    (h3 : ∀ z w v, f z = f w → f z = f v → z = w ∨ z = v ∨ w = v)
    (P : Finset Circle) (hP : ∀ z, z ∈ P ↔ f z ∈ A) :
    ((P.image f : Finset X) : Set X) = A ∧ P.card = 2 * (P.image f).card := by
  classical
  have hA' : ((P.image f : Finset X) : Set X) = A := by
    ext p
    simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe]
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact (hP z).1 hz
    · intro hp
      obtain ⟨a, -, -, ha, -⟩ := hA p hp
      exact ⟨a, (hP a).2 (ha ▸ hp), ha⟩
  have hfib : ∀ p ∈ P.image f, (P.filter fun a => f a = p).card = 2 := by
    intro p hp
    have hpA : p ∈ A := hA' ▸ Finset.mem_coe.2 hp
    obtain ⟨a, b, hab, ha, hb⟩ := hA p hpA
    rw [Finset.card_eq_two]
    refine ⟨a, b, hab, ?_⟩
    ext v
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨-, hv⟩
      rcases h3 a b v (ha.trans hb.symm) (ha.trans hv.symm) with e | e | e
      · exact absurd e hab
      · exact Or.inl e.symm
      · exact Or.inr e.symm
    · rintro (rfl | rfl)
      · exact ⟨(hP _).2 (ha ▸ hpA), ha⟩
      · exact ⟨(hP _).2 (hb ▸ hpA), hb⟩
  have hsum := Finset.card_eq_sum_card_image f P
  rw [Finset.sum_const_nat hfib] at hsum
  exact ⟨hA', by rw [hsum, mul_comm]⟩


theorem finite_and_ncard {X : Type*} (f : Circle → X) (A : Set X)
    (hA : ∀ p ∈ A, ∃ z w, z ≠ w ∧ f z = p ∧ f w = p)
    (h3 : ∀ z w v, f z = f w → f z = f v → z = w ∨ z = v ∨ w = v)
    (D : LinearChordDiagram) (θ : ℕ → ℝ) (hθ : StrictMonoOn θ (Iio (2 * D.degree)))
    (h2π : ∀ i < 2 * D.degree, θ i < θ 0 + 2 * π)
    (hiff : ∀ z w, (z ≠ w ∧ f z = f w ∧ f z ∈ A) ↔
      ∃ i < 2 * D.degree, z = Circle.exp (θ i) ∧ w = Circle.exp (θ (D.pair i))) :
    A.Finite ∧ A.ncard = D.degree := by
  classical
  set P : Finset Circle := (Finset.range (2 * D.degree)).image fun i => Circle.exp (θ i)
  have hP : ∀ z, z ∈ P ↔ f z ∈ A := by
    intro z
    constructor
    · intro hz
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hz
      exact ((hiff _ _).2 ⟨i, Finset.mem_range.1 hi, rfl, rfl⟩).2.2
    · intro hz
      obtain ⟨a, b, hab, ha, hb⟩ := hA _ hz
      have key : ∀ w, z ≠ w → f w = f z → z ∈ P := fun w hzw hw => by
        obtain ⟨i, hi, rfl, -⟩ := (hiff z w).1 ⟨hzw, hw.symm, hz⟩
        exact Finset.mem_image.2 ⟨i, Finset.mem_range.2 hi, rfl⟩
      by_cases hza : z = a
      · exact key b (fun e => hab (hza.symm.trans e)) hb
      · exact key a hza ha
  have hcardP : P.card = 2 * D.degree := card_image_exp hθ h2π
  obtain ⟨hA', hsum⟩ := card_eq_two_mul f A hA h3 P hP
  refine ⟨hA' ▸ Finset.finite_toSet _, ?_⟩
  rw [← hA', Set.ncard_coe_finset]
  omega


def Marks (R : Circle → Circle → Prop) (D : LinearChordDiagram) (θ : ℕ → ℝ) : Prop :=
  StrictMonoOn θ (Iio (2 * D.degree)) ∧ (∀ i < 2 * D.degree, θ i < θ 0 + 2 * π) ∧
    ∀ z w, R z w ↔ ∃ i < 2 * D.degree, z = Circle.exp (θ i) ∧ w = Circle.exp (θ (D.pair i))

def fwd (N k j : ℕ) : ℕ := if j + k < N then j + k else j + k - N

def bwd (N k x : ℕ) : ℕ := if k ≤ x then x - k else x + N - k

theorem fwd_lt {N k j : ℕ} (hj : j < N) (hk : k < N) : fwd N k j < N := by
  unfold fwd; split_ifs <;> omega

theorem bwd_lt {N k x : ℕ} (hx : x < N) (hk : k < N) : bwd N k x < N := by
  unfold bwd; split_ifs <;> omega

theorem fwd_bwd {N k x : ℕ} (hx : x < N) (hk : k < N) : fwd N k (bwd N k x) = x := by
  unfold fwd bwd; split_ifs <;> omega

theorem bwd_fwd {N k j : ℕ} (hj : j < N) (hk : k < N) : bwd N k (fwd N k j) = j := by
  unfold fwd bwd; split_ifs <;> omega

theorem mod_eq_ite {a N : ℕ} (h : a < 2 * N) : a % N = if a < N then a else a - N := by
  split_ifs with h'
  · exact Nat.mod_eq_of_lt h'
  · rw [Nat.mod_eq_sub_mod (not_lt.1 h'), Nat.mod_eq_of_lt (by omega)]

def shift (D : LinearChordDiagram) (k : ℕ) (hk : k < 2 * D.degree) : LinearChordDiagram where
  degree := D.degree
  pair j := if j < 2 * D.degree then bwd (2 * D.degree) k (D.pair (fwd (2 * D.degree) k j))
    else j
  pair_pair j := by
    by_cases hj : j < 2 * D.degree
    · have h1 := fwd_lt hj hk
      have h2 := pair_lt D h1
      rw [if_pos hj, if_pos (bwd_lt h2 hk), fwd_bwd h2 hk, D.pair_pair, bwd_fwd hj hk]
    · rw [if_neg hj, if_neg hj]
  pair_eq_self j := by
    by_cases hj : j < 2 * D.degree
    · rw [if_pos hj]
      have hx := fwd_lt hj hk
      constructor
      · intro h
        have h' := congrArg (fwd (2 * D.degree) k) h
        rw [fwd_bwd (pair_lt D hx) hk] at h'
        exact absurd h' (pair_ne D hx)
      · intro h; omega
    · rw [if_neg hj]
      exact ⟨fun _ => by omega, fun _ => rfl⟩

theorem shift_zero (D : LinearChordDiagram) (hk : 0 < 2 * D.degree) : shift D 0 hk = D := by
  ext j
  · rfl
  · show (if j < 2 * D.degree then bwd _ 0 (D.pair (fwd _ 0 j)) else j) = D.pair j
    split_ifs with hj
    · have e1 : fwd (2 * D.degree) 0 j = j := by unfold fwd; split_ifs <;> omega
      rw [e1]
      unfold bwd; split_ifs <;> omega
    · exact ((D.pair_eq_self j).2 (by omega)).symm

theorem isRotation_shift (D : LinearChordDiagram) {k : ℕ} (hk : k + 1 < 2 * D.degree) :
    LinearChordDiagram.IsCutShift (shift D k (by omega)) (shift D (k + 1) hk) := by
  refine ⟨rfl, fun i hi => ?_⟩
  have hi' : i < 2 * D.degree := hi
  have hN : 0 < 2 * D.degree := by omega
  show (if i < 2 * D.degree then bwd _ (k + 1) (D.pair (fwd _ (k + 1) i)) else i) =
    ((if (i + 1) % (2 * D.degree) < 2 * D.degree then
      bwd _ k (D.pair (fwd _ k ((i + 1) % (2 * D.degree)))) else (i + 1) % (2 * D.degree)) +
      (2 * D.degree - 1)) % (2 * D.degree)
  rw [if_pos hi', if_pos (Nat.mod_lt _ hN)]
  have e : fwd (2 * D.degree) k ((i + 1) % (2 * D.degree)) = fwd (2 * D.degree) (k + 1) i := by
    rw [mod_eq_ite (by omega)]
    unfold fwd; split_ifs <;> omega
  rw [e]
  have hq := pair_lt D (fwd_lt hi' hk)
  generalize D.pair (fwd (2 * D.degree) (k + 1) i) = q at hq ⊢
  have hb := bwd_lt hq (show k < 2 * D.degree by omega)
  rw [mod_eq_ite (by omega)]
  unfold bwd at hb ⊢; split_ifs <;> omega

theorem mk_shift (D : LinearChordDiagram) :
    ∀ k (hk : k < 2 * D.degree), ChordDiagram.mk (shift D k hk) = ChordDiagram.mk D
  | 0, hk => congrArg _ (shift_zero D hk)
  | k + 1, hk => (Quot.sound (isRotation_shift D hk)).symm.trans (mk_shift D k (by omega))

theorem marks_points {R : Circle → Circle → Prop} {D : LinearChordDiagram} {θ : ℕ → ℝ}
    (h : Marks R D θ) (z : Circle) :
    (∃ w, R z w) ↔ ∃ i < 2 * D.degree, z = Circle.exp (θ i) :=
  ⟨fun ⟨w, hw⟩ => let ⟨i, hi, hz, _⟩ := (h.2.2 z w).1 hw; ⟨i, hi, hz⟩,
    fun ⟨i, hi, hz⟩ => ⟨_, (h.2.2 z _).2 ⟨i, hi, hz, rfl⟩⟩⟩

theorem mk_eq_of_marks {R : Circle → Circle → Prop} {D D' : LinearChordDiagram}
    {θ θ' : ℕ → ℝ} (h : Marks R D θ) (h' : Marks R D' θ') :
    ChordDiagram.mk D = ChordDiagram.mk D' := by
  classical
  have hpts : ∀ z, (∃ i < 2 * D.degree, z = Circle.exp (θ i)) ↔
      ∃ j < 2 * D'.degree, z = Circle.exp (θ' j) := fun z =>
    (marks_points h z).symm.trans (marks_points h' z)
  obtain ⟨hθ, h2π, hR⟩ := h
  obtain ⟨hθ', h2π', hR'⟩ := h'
  have hdeg : D'.degree = D.degree := by
    have e : ((Finset.range (2 * D.degree)).image fun i => Circle.exp (θ i)) =
        (Finset.range (2 * D'.degree)).image fun i => Circle.exp (θ' i) := by
      ext z
      simp only [Finset.mem_image, Finset.mem_range]
      constructor
      · rintro ⟨i, hi, rfl⟩
        obtain ⟨j, hj, e⟩ := (hpts _).1 ⟨i, hi, rfl⟩
        exact ⟨j, hj, e.symm⟩
      · rintro ⟨j, hj, rfl⟩
        obtain ⟨i, hi, e⟩ := (hpts _).2 ⟨j, hj, rfl⟩
        exact ⟨i, hi, e.symm⟩
    have := congrArg Finset.card e
    rw [card_image_exp hθ h2π, card_image_exp hθ' h2π'] at this
    omega
  set N := 2 * D.degree with hNdef
  rw [hdeg] at hθ' h2π' hR' hpts
  by_cases hN0 : N = 0
  · congr 1
    ext j
    · omega
    · rw [(D.pair_eq_self j).2 (by omega), (D'.pair_eq_self j).2 (by omega)]
  have hNpos : 0 < N := Nat.pos_of_ne_zero hN0
  obtain ⟨k, hk, hk0⟩ := (hpts (Circle.exp (θ' 0))).2 ⟨0, hNpos, rfl⟩
  set θ2 : ℕ → ℝ := fun j => if j + k < N then θ (j + k) else θ (j + k - N) + 2 * π
  have hexp2 : ∀ j, Circle.exp (θ2 j) = Circle.exp (θ (fwd N k j)) := by
    intro j
    simp only [θ2, fwd]
    split_ifs
    · rfl
    · exact Circle.exp_add_two_pi _
  have hwin2 : ∀ j < N, θ k ≤ θ2 j ∧ θ2 j < θ k + 2 * π := by
    intro j hj
    simp only [θ2]
    have h0k := le_of_strictMonoOn hθ hk
    split_ifs with hjk
    · exact ⟨hθ.monotoneOn hk hjk (by omega), (h2π _ hjk).trans_le (by linarith)⟩
    · have h1 := le_of_strictMonoOn hθ (show j + k - N < N by omega)
      have h2 := h2π k hk
      refine ⟨by linarith, ?_⟩
      have h3 := hθ (show j + k - N < N by omega) hk (by omega)
      linarith
  have hmono2 : StrictMonoOn θ2 (Iio N) := by
    intro a ha b hb hab
    have ha' : a < N := ha
    have hb' : b < N := hb
    simp only [θ2]
    split_ifs with h1 h2 h2
    · exact hθ h1 h2 (by omega)
    · have := h2π (a + k) h1
      have := le_of_strictMonoOn hθ (show b + k - N < N by omega)
      linarith
    · omega
    · have := hθ (show a + k - N < N by omega) (show b + k - N < N by omega) (by omega)
      linarith
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 hk0
  set θ3 : ℕ → ℝ := fun j => θ' j - m * (2 * π)
  have hexp3 : ∀ j, Circle.exp (θ3 j) = Circle.exp (θ' j) := fun j =>
    Circle.exp_eq_exp.2 ⟨-m, by simp only [θ3, Int.cast_neg]; ring⟩
  have hθ30 : θ3 0 = θ k := by simp only [θ3]; linarith
  have hmono3 : StrictMonoOn θ3 (Iio N) := fun a ha b hb hab => by
    simp only [θ3]; linarith [hθ' ha hb hab]
  have hwin3 : ∀ j < N, θ k ≤ θ3 j ∧ θ3 j < θ k + 2 * π := by
    intro j hj
    have h1 := le_of_strictMonoOn hmono3 hj
    have h2 := h2π' j hj
    rw [hθ30] at h1
    refine ⟨h1, ?_⟩
    simp only [θ3] at hθ30 ⊢
    linarith
  set T : Finset ℝ := (Finset.range N).image θ2
  have hT : T.card = N := by
    rw [Finset.card_image_of_injOn, Finset.card_range]
    intro a ha b hb e
    exact hmono2.injOn (Finset.mem_range.1 ha) (Finset.mem_range.1 hb) e
  have hmem3 : ∀ j < N, θ3 j ∈ T := by
    intro j hj
    obtain ⟨i, hi, e⟩ := (hpts (Circle.exp (θ' j))).2 ⟨j, hj, rfl⟩
    have e' : Circle.exp (θ3 j) = Circle.exp (θ2 (bwd N k i)) := by
      rw [hexp3, hexp2, fwd_bwd hi hk, e]
    have hb := bwd_lt hi hk
    rw [eq_of_exp_eq_window (hwin3 j hj).1 (hwin3 j hj).2 (hwin2 _ hb).1 (hwin2 _ hb).2 e']
    exact Finset.mem_image.2 ⟨_, Finset.mem_range.2 hb, rfl⟩
  have hf2 := Finset.orderEmbOfFin_unique hT (f := fun j : Fin N => θ2 j)
    (fun j => Finset.mem_image.2 ⟨j, Finset.mem_range.2 j.2, rfl⟩)
    (fun a b hab => hmono2 a.2 b.2 hab)
  have hf3 := Finset.orderEmbOfFin_unique hT (f := fun j : Fin N => θ3 j)
    (fun j => hmem3 j j.2) (fun a b hab => hmono3 a.2 b.2 hab)
  have hexp : ∀ j < N, Circle.exp (θ' j) = Circle.exp (θ (fwd N k j)) := by
    intro j hj
    have := congrFun (hf3.trans hf2.symm) ⟨j, hj⟩
    rw [← hexp3, ← hexp2]
    exact congrArg Circle.exp this
  have hpair : ∀ j < N, D'.pair j = bwd N k (D.pair (fwd N k j)) := by
    intro j hj
    have hj' : j < 2 * D'.degree := by omega
    have hpj := pair_lt D' hj'
    obtain ⟨i, hi, e1, e2⟩ := (hR _ _).1 ((hR' _ _).2 ⟨j, hj, rfl, rfl⟩)
    rw [hexp j hj] at e1
    rw [hexp _ (by omega)] at e2
    have := eq_of_exp_eq hθ h2π (fwd_lt hj hk) hi e1
    have h2 := eq_of_exp_eq hθ h2π (fwd_lt (show D'.pair j < N by omega) hk) (pair_lt D hi) e2
    rw [this, ← h2, bwd_fwd (by omega) hk]
  have hD' : shift D k hk = D' := by
    ext j
    · exact hdeg.symm
    · show (if j < N then bwd N k (D.pair (fwd N k j)) else j) = D'.pair j
      split_ifs with hj
      · exact (hpair j hj).symm
      · exact ((D'.pair_eq_self j).2 (by omega)).symm
  rw [← hD', mk_shift]


theorem exists_marks {X : Type*} (f : Circle → X) (A : Set X) (hfin : A.Finite)
    (hA : ∀ p ∈ A, ∃ z w, z ≠ w ∧ f z = p ∧ f w = p)
    (h3 : ∀ z w v, f z = f w → f z = f v → z = w ∨ z = v ∨ w = v) :
    ∃ (D : LinearChordDiagram) (θ : ℕ → ℝ),
      Marks (fun z w => z ≠ w ∧ f z = f w ∧ f z ∈ A) D θ := by
  classical
  have hPfin : (f ⁻¹' A).Finite := by
    refine (hfin.biUnion fun p hp => ?_).subset (s := ⋃ p ∈ A, {z | f z = p})
      (fun z hz => Set.mem_biUnion hz rfl)
    obtain ⟨a, b, hab, ha, hb⟩ := hA p hp
    refine (Set.toFinite {a, b}).subset fun v hv => ?_
    rcases h3 a b v (ha.trans hb.symm) (ha.trans (show f v = p from hv).symm) with e | e | e
    · exact absurd e hab
    · exact Or.inl e.symm
    · exact Or.inr e.symm
  set P := hPfin.toFinset
  have hP : ∀ z, z ∈ P ↔ f z ∈ A := fun z => by
    rw [Set.Finite.mem_toFinset]; rfl
  obtain ⟨-, hcard⟩ := card_eq_two_mul f A hA h3 P hP
  set T : Finset ℝ := P.image fun z : Circle => Complex.arg (z : ℂ)
  set M := T.card
  have hTP : M = P.card := Finset.card_image_of_injective _ Circle.injective_arg
  set θ : ℕ → ℝ := fun j => if h : j < M then T.orderEmbOfFin rfl ⟨j, h⟩ else 0
  have hθT : ∀ j < M, θ j ∈ T := fun j hj => by
    simp only [θ, dif_pos hj]
    exact Finset.orderEmbOfFin_mem _ _ _
  have hθmono : StrictMonoOn θ (Iio M) := fun a ha b hb hab => by
    simp only [θ, dif_pos (show a < M from ha), dif_pos (show b < M from hb)]
    exact (T.orderEmbOfFin rfl).strictMono (Fin.mk_lt_mk.2 hab)
  have hθP : ∀ j < M, Circle.exp (θ j) ∈ P := fun j hj => by
    obtain ⟨z, hz, e⟩ := Finset.mem_image.1 (hθT j hj)
    rw [← e, Circle.exp_arg]
    exact hz
  have hPθ : ∀ z ∈ P, ∃ j < M, z = Circle.exp (θ j) := fun z hz => by
    have hzT : Complex.arg (z : ℂ) ∈ (T : Set ℝ) := Finset.mem_image.2 ⟨z, hz, rfl⟩
    rw [← Finset.range_orderEmbOfFin T rfl] at hzT
    obtain ⟨j, hj⟩ := hzT
    refine ⟨j, j.2, ?_⟩
    simp only [θ, Fin.eta, hj]
    rw [dif_pos (show (j : ℕ) < M from j.2), Circle.exp_arg]
  have h2π : ∀ i < M, θ i < θ 0 + 2 * π := fun i hi => by
    obtain ⟨z, -, e⟩ := Finset.mem_image.1 (hθT i hi)
    obtain ⟨w, -, e0⟩ := Finset.mem_image.1 (hθT 0 (by omega))
    rw [← e, ← e0]
    linarith [Complex.arg_le_pi (z : ℂ), Complex.neg_pi_lt_arg (w : ℂ)]
  set Q : ℕ → ℕ → Prop := fun j j' =>
    j' < M ∧ j' ≠ j ∧ f (Circle.exp (θ j')) = f (Circle.exp (θ j))
  have hQex : ∀ j < M, ∃ j', Q j j' := fun j hj => by
    have hz := (hP _).1 (hθP j hj)
    obtain ⟨a, b, hab, ha, hb⟩ := hA _ hz
    have key : ∀ w, w ≠ Circle.exp (θ j) → f w = f (Circle.exp (θ j)) → ∃ j', Q j j' :=
      fun w hw hfw => by
        obtain ⟨j', hj', rfl⟩ := hPθ w ((hP w).2 (hfw ▸ hz))
        exact ⟨j', hj', fun e => hw (e ▸ rfl), hfw⟩
    by_cases hza : Circle.exp (θ j) = a
    · exact key b (fun e => hab (hza.symm.trans e.symm)) (hb.trans ha.symm ▸ hza ▸ rfl)
    · exact key a (Ne.symm hza) ha
  have hQuniq : ∀ j j₁ j₂, j < M → Q j j₁ → Q j j₂ → j₁ = j₂ := by
    rintro j j₁ j₂ hj ⟨h1, n1, e1⟩ ⟨h2, n2, e2⟩
    rcases h3 _ _ _ e1.symm e2.symm with e | e | e
    · exact absurd (eq_of_exp_eq hθmono h2π hj h1 e).symm n1
    · exact absurd (eq_of_exp_eq hθmono h2π hj h2 e).symm n2
    · exact eq_of_exp_eq hθmono h2π h1 h2 e
  set pr : ℕ → ℕ := fun j => if h : j < M then Classical.choose (hQex j h) else j
  have hprQ : ∀ j < M, Q j (pr j) := fun j hj => by
    simp only [pr, dif_pos hj]
    exact Classical.choose_spec (hQex j hj)
  have hpr_ge : ∀ j, M ≤ j → pr j = j := fun j hj => by
    simp only [pr, dif_neg (not_lt.2 hj)]
  have hM : M = 2 * (P.image f).card := hTP.trans hcard
  let D : LinearChordDiagram :=
    { degree := (P.image f).card
      pair := pr
      pair_pair := fun j => by
        by_cases hj : j < M
        · obtain ⟨h1, n1, e1⟩ := hprQ j hj
          exact hQuniq (pr j) _ _ h1 (hprQ _ h1) ⟨hj, n1.symm, e1.symm⟩
        · rw [hpr_ge j (not_lt.1 hj), hpr_ge j (not_lt.1 hj)]
      pair_eq_self := fun j => by
        by_cases hj : j < M
        · exact ⟨fun e => absurd e (hprQ j hj).2.1, fun h => by omega⟩
        · exact ⟨fun _ => by omega, fun _ => hpr_ge j (not_lt.1 hj)⟩ }
  have hDM : 2 * D.degree = M := hM.symm
  refine ⟨D, θ, hDM ▸ hθmono, hDM ▸ h2π, fun z w => ?_⟩
  rw [hDM]
  constructor
  · rintro ⟨hzw, hf, hzA⟩
    obtain ⟨i, hi, rfl⟩ := hPθ z ((hP z).2 hzA)
    obtain ⟨i', hi', rfl⟩ := hPθ w ((hP w).2 (hf ▸ hzA))
    refine ⟨i, hi, rfl, ?_⟩
    show Circle.exp (θ i') = Circle.exp (θ (pr i))
    rw [hQuniq i (pr i) i' hi (hprQ i hi) ⟨hi', fun e => hzw (e ▸ rfl), hf.symm⟩]
  · rintro ⟨i, hi, rfl, rfl⟩
    obtain ⟨h1, n1, e1⟩ := hprQ i hi
    exact ⟨fun e => n1 (eq_of_exp_eq hθmono h2π hi h1 e).symm, e1.symm,
      (hP _).1 (hθP i hi)⟩



theorem mdifferentiable_toFun (K : SingularKnot) :
    MDifferentiable (𝓡 1) 𝓘(ℝ, ℝ³) K.toFun :=
  Manifold.mdifferentiable_circle_of_contDiff_comp_exp K.contDiff'

theorem mem_doublePoints (K : SingularKnot) {z w : Circle} (hzw : z ≠ w)
    (h : K.toFun z = K.toFun w) : K.toFun z ∈ K.doublePoints :=
  K.isDoublePoint' z w hzw h

theorem exists_pair (K : SingularKnot) (p : ℝ³) (hp : p ∈ K.doublePoints) :
    ∃ z w, z ≠ w ∧ K.toFun z = p ∧ K.toFun w = p := by
  obtain ⟨a, b, hab, hpre, -⟩ := hp
  have ha : a ∈ K.toFun ⁻¹' {p} := by rw [hpre]; exact Or.inl rfl
  have hb : b ∈ K.toFun ⁻¹' {p} := by rw [hpre]; exact Or.inr rfl
  exact ⟨a, b, hab, ha, hb⟩

theorem eq_or_eq_or_eq (K : SingularKnot) (z w v : Circle) (hw : K.toFun z = K.toFun w)
    (hv : K.toFun z = K.toFun v) : z = w ∨ z = v ∨ w = v := by
  by_cases hzw : z = w
  · exact Or.inl hzw
  obtain ⟨a, b, -, hpre, -⟩ := K.isDoublePoint' z w hzw hw
  have mem : ∀ x, K.toFun x = K.toFun z → x = a ∨ x = b := by
    intro x hx
    have : x ∈ K.toFun ⁻¹' {K.toFun z} := hx
    rw [hpre] at this
    exact this
  rcases mem z rfl with hz | hz <;> rcases mem w hw.symm with hw' | hw' <;>
    rcases mem v hv.symm with hv' | hv' <;>
    first
    | exact Or.inl (hz.trans hw'.symm)
    | exact Or.inr (Or.inl (hz.trans hv'.symm))
    | exact Or.inr (Or.inr (hw'.trans hv'.symm))

theorem linearIndependent_deriv (K : SingularKnot) {s t : ℝ}
    (hst : Circle.exp s ≠ Circle.exp t) (h : K.toFun (Circle.exp s) = K.toFun (Circle.exp t)) :
    LinearIndependent ℝ ![deriv (fun t => K.toFun (Circle.exp t)) s,
      deriv (fun t => K.toFun (Circle.exp t)) t] :=
  ((K.isDoublePoint' _ _ hst h).circle_pair (mdifferentiable_toFun K) hst rfl h.symm).2

theorem exists_injOn_of_hasStrictFDerivAt {E G : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup G] [NormedSpace ℝ G]
    [FiniteDimensional ℝ G] {f : E → G} {L : E →L[ℝ] G} {a : E}
    (hf : HasStrictFDerivAt f L a) (hL : Function.Injective L) : ∃ U ∈ 𝓝 a, InjOn f U := by
  have hcl : IsClosed (Set.range L) := by
    have := (LinearMap.range (L : E →ₗ[ℝ] G)).closed_of_finiteDimensional
    rwa [LinearMap.coe_range] at this
  obtain ⟨K, hK⟩ := L.antilipschitz_of_injective_of_isClosed_range hL hcl
  have hb : ∀ v, ‖v‖ ≤ K * ‖L v‖ := fun v => by
    simpa [dist_eq_norm] using hK.le_mul_dist v 0
  have hc : (0 : ℝ) < 1 / (2 * ((K : ℝ) + 1)) := by positivity
  have h := hf.isLittleO.def hc
  rw [nhds_prod_eq] at h
  obtain ⟨U, hU, hUU⟩ := Filter.eventually_prod_self_iff'.1 h
  refine ⟨U, hU, fun x hx y hy hxy => ?_⟩
  have h1 := hUU x hx y hy
  simp only [hxy, sub_self, zero_sub, norm_neg] at h1
  have h2 := hb (x - y)
  have h1' : 2 * ((K : ℝ) + 1) * ‖L (x - y)‖ ≤ ‖x - y‖ := by
    rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity)] at h1
    linarith
  have h0 : ‖L (x - y)‖ = 0 := by
    have := K.2
    nlinarith [norm_nonneg (L (x - y))]
  rw [norm_eq_zero, map_sub, sub_eq_zero] at h0
  exact hL h0

theorem finite_doublePoints (K : SingularKnot) : K.doublePoints.Finite := by
  set F : ℝ → ℝ³ := fun t => K.toFun (Circle.exp t) with hFdef
  have hF : ContDiff ℝ ∞ F := K.contDiff'
  have hper : ∀ (m : ℤ) x, F (x + m * (2 * π)) = F x := by
    intro m x
    simp only [hFdef, Circle.exp_add, Circle.exp_int_mul_two_pi, mul_one]
  have hstrict : ∀ t, HasStrictDerivAt F (deriv F t) t := fun t =>
    hF.contDiffAt.hasStrictDerivAt (by simp)
  have hlift : ∀ z : Circle, ∃ t ∈ Icc 0 (2 * π), Circle.exp t = z := by
    intro z
    obtain ⟨t, rfl⟩ := Circle.exp_surjective z
    have hI := toIcoMod_mem_Ico two_pi_pos 0 t
    rw [zero_add] at hI
    refine ⟨toIcoMod two_pi_pos 0 t, Ico_subset_Icc_self hI, ?_⟩
    rw [← self_sub_toIcoDiv_zsmul]
    exact Circle.periodic_exp.sub_zsmul_eq _
  let Z : Set (ℝ × ℝ) := {q | q ∈ Icc 0 (2 * π) ×ˢ Icc 0 (2 * π) ∧ F q.1 = F q.2 ∧
    Circle.exp q.1 ≠ Circle.exp q.2}
  have hloc : ∀ x : ℝ × ℝ, ∃ U ∈ 𝓝 x, (Z ∩ U).Finite := by
    rintro ⟨t₀, s₀⟩
    by_cases hne : F t₀ = F s₀
    swap
    · refine ⟨{q | F q.1 ≠ F q.2}, (isOpen_ne_fun (hF.continuous.comp continuous_fst)
        (hF.continuous.comp continuous_snd)).mem_nhds hne, ?_⟩
      exact Set.finite_empty.subset fun q hq => hq.2 hq.1.2.1
    by_cases hexp : Circle.exp t₀ = Circle.exp s₀
    · obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 hexp
      have hL : Function.Injective
          (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (deriv F t₀)) := fun a b h => by
        have h' : a • deriv F t₀ = b • deriv F t₀ := by simpa using h
        exact smul_left_injective ℝ (K.deriv_ne_zero' t₀) h'
      obtain ⟨V, hV, hinj⟩ :=
        exists_injOn_of_hasStrictFDerivAt (hstrict t₀).hasStrictFDerivAt hL
      refine ⟨(fun q : ℝ × ℝ => q.1) ⁻¹' V ∩ (fun q : ℝ × ℝ => q.2 + m * (2 * π)) ⁻¹' V,
        Filter.inter_mem (continuous_fst.continuousAt.preimage_mem_nhds hV)
          ((continuous_snd.add continuous_const).continuousAt.preimage_mem_nhds
            (by simpa [← hm] using hV)), ?_⟩
      refine Set.finite_empty.subset fun q hq => ?_
      have h := hinj hq.2.1 hq.2.2 (hq.1.2.1.trans (hper m q.2).symm)
      exact hq.1.2.2 (Circle.exp_eq_exp.2 ⟨m, h⟩)
    have hli := LinearIndependent.pair_iff.1 (linearIndependent_deriv K hexp hne)
    let L : ℝ × ℝ →L[ℝ] ℝ³ :=
      (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (deriv F t₀)).comp
          (ContinuousLinearMap.fst ℝ ℝ ℝ) -
        (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (deriv F s₀)).comp
          (ContinuousLinearMap.snd ℝ ℝ ℝ)
    have hG1 : HasStrictFDerivAt (fun q : ℝ × ℝ => F q.1)
        ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (deriv F t₀)).comp
          (ContinuousLinearMap.fst ℝ ℝ ℝ)) (t₀, s₀) :=
      (hstrict t₀).hasStrictFDerivAt.comp (t₀, s₀) (hasStrictFDerivAt_fst (p := (t₀, s₀)))
    have hG2 : HasStrictFDerivAt (fun q : ℝ × ℝ => F q.2)
        ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (deriv F s₀)).comp
          (ContinuousLinearMap.snd ℝ ℝ ℝ)) (t₀, s₀) :=
      (hstrict s₀).hasStrictFDerivAt.comp (t₀, s₀) (hasStrictFDerivAt_snd (p := (t₀, s₀)))
    have hG : HasStrictFDerivAt (fun q : ℝ × ℝ => F q.1 - F q.2) L (t₀, s₀) := hG1.sub hG2
    have hL : Function.Injective L := by
      rw [injective_iff_map_eq_zero]
      rintro ⟨α, β⟩ h
      have h' : α • deriv F t₀ - β • deriv F s₀ = 0 := by simpa [L] using h
      obtain ⟨h1, h2⟩ := hli α (-β) (by
        simpa only [Matrix.cons_val_zero, Matrix.cons_val_one, neg_smul,
          ← sub_eq_add_neg] using h')
      exact Prod.ext h1 (neg_eq_zero.1 h2)
    obtain ⟨U, hU, hinj⟩ := exists_injOn_of_hasStrictFDerivAt hG hL
    refine ⟨U, hU, (Set.finite_singleton (t₀, s₀)).subset fun q hq => ?_⟩
    refine hinj hq.2 (mem_of_mem_nhds hU) ?_
    show F q.1 - F q.2 = F t₀ - F s₀
    rw [hq.1.2.1, hne, sub_self, sub_self]
  have hC : IsCompact (Icc 0 (2 * π) ×ˢ Icc 0 (2 * π)) := isCompact_Icc.prod isCompact_Icc
  choose U hU hfin using hloc
  obtain ⟨t, -, hcov⟩ := hC.elim_nhds_subcover U fun x _ => hU x
  have hZ : Z.Finite := by
    refine (t.finite_toSet.biUnion fun x _ => hfin x).subset fun q hq => ?_
    have := hcov hq.1
    simp only [mem_iUnion₂] at this ⊢
    obtain ⟨x, hx, hqx⟩ := this
    exact ⟨x, hx, hq, hqx⟩
  refine (hZ.image fun q => F q.1).subset fun p hp => ?_
  obtain ⟨z, w, hzw, hz, hw⟩ := exists_pair K p hp
  obtain ⟨t₁, ht₁, rfl⟩ := hlift z
  obtain ⟨s₁, hs₁, rfl⟩ := hlift w
  exact ⟨(t₁, s₁), ⟨⟨ht₁, hs₁⟩, hz.trans hw.symm, hzw⟩, hz⟩

theorem realization_iff (K : SingularKnot) (D : LinearChordDiagram) (θ : ℕ → ℝ)
    (hθ : StrictMonoOn θ (Iio (2 * D.degree))) (h2π : ∀ i < 2 * D.degree, θ i < θ 0 + 2 * π) :
    (∀ z w, K.toFun z = K.toFun w ↔ z = w ∨
        ∃ i < 2 * D.degree, z = Circle.exp (θ i) ∧ w = Circle.exp (θ (D.pair i))) ↔
      ∀ z w, (z ≠ w ∧ K.toFun z = K.toFun w ∧ K.toFun z ∈ K.doublePoints) ↔
        ∃ i < 2 * D.degree, z = Circle.exp (θ i) ∧ w = Circle.exp (θ (D.pair i)) := by
  have hne : ∀ z w, (∃ i < 2 * D.degree, z = Circle.exp (θ i) ∧
      w = Circle.exp (θ (D.pair i))) → z ≠ w := by
    rintro z w ⟨i, hi, rfl, rfl⟩ e
    exact pair_ne D hi (eq_of_exp_eq hθ h2π (pair_lt D hi) hi e.symm)
  constructor
  · intro hK z w
    constructor
    · rintro ⟨hzw, h, -⟩
      exact ((hK z w).1 h).resolve_left hzw
    · intro hc
      have h := (hK z w).2 (Or.inr hc)
      exact ⟨hne z w hc, h, mem_doublePoints K (hne z w hc) h⟩
  · intro hK z w
    constructor
    · intro h
      by_cases hzw : z = w
      · exact Or.inl hzw
      · exact Or.inr ((hK z w).1 ⟨hzw, h, mem_doublePoints K hzw h⟩)
    · rintro (rfl | hc)
      · rfl
      · exact ((hK z w).2 hc).2.1

theorem isRealizedBy_iff_printed (K : SingularKnot) (C : ChordDiagram) :
    C.IsRealizedBy K.toFun ↔ PrintedSymbol K C := by
  constructor
  · rintro ⟨-, -, D, θ, rfl, hθ, h2π, hK, -⟩
    have hK' := (realization_iff K D θ hθ h2π).1 hK
    obtain ⟨hfin, hcard⟩ := finite_and_ncard K.toFun K.doublePoints (exists_pair K)
      (eq_or_eq_or_eq K) D θ hθ h2π hK'
    exact ⟨hfin, hcard.symm, D, θ, rfl, hθ, h2π, hK'⟩
  · rintro ⟨-, -, D, θ, rfl, hθ, h2π, hK⟩
    refine ⟨K.contDiff', K.deriv_ne_zero', D, θ, rfl, hθ, h2π,
      (realization_iff K D θ hθ h2π).2 hK, fun i hi => ?_⟩
    have hc := (hK _ _).2 ⟨i, hi, rfl, rfl⟩
    exact linearIndependent_deriv K hc.1 hc.2.1

theorem degree_eq_ncard_of_isRealizedBy {K : SingularKnot} {C : ChordDiagram}
    (h : C.IsRealizedBy K.toFun) : C.degree = K.doublePoints.ncard :=
  ((isRealizedBy_iff_printed K C).1 h).2.1

theorem isRealizedBy_iff_marks (K : SingularKnot) (C : ChordDiagram) :
    C.IsRealizedBy K.toFun ↔ K.doublePoints.Finite ∧ C.degree = K.doublePoints.ncard ∧
      ∃ (D : LinearChordDiagram) (θ : ℕ → ℝ), ChordDiagram.mk D = C ∧
        Marks (fun z w => z ≠ w ∧ K.toFun z = K.toFun w ∧ K.toFun z ∈ K.doublePoints) D θ :=
  isRealizedBy_iff_printed K C

theorem existsUnique_isRealizedBy_of_finite (K : SingularKnot) (hfin : K.doublePoints.Finite) :
    ∃! C : ChordDiagram, C.IsRealizedBy K.toFun := by
  obtain ⟨D, θ, hD⟩ := exists_marks K.toFun K.doublePoints hfin (exists_pair K)
    (eq_or_eq_or_eq K)
  obtain ⟨-, hcard⟩ := finite_and_ncard K.toFun K.doublePoints (exists_pair K)
    (eq_or_eq_or_eq K) D θ hD.1 hD.2.1 hD.2.2
  have hC : (ChordDiagram.mk D).IsRealizedBy K.toFun :=
    (isRealizedBy_iff_marks K _).2 ⟨hfin, hcard.symm, D, θ, rfl, hD⟩
  refine ⟨_, hC, fun C h => ?_⟩
  obtain ⟨-, -, D', θ', rfl, h'⟩ := (isRealizedBy_iff_marks K C).1 h
  exact (mk_eq_of_marks hD h').symm

theorem existsUnique_isRealizedBy (K : SingularKnot) :
    ∃! C : ChordDiagram, C.IsRealizedBy K.toFun :=
  existsUnique_isRealizedBy_of_finite K (finite_doublePoints K)

end ChordDiagramSymbolAgreement

theorem SingularKnot.existsUnique_isRealizedBy (K : SingularKnot) :
    ∃! C : ChordDiagram, C.IsRealizedBy K.toFun :=
  ChordDiagramSymbolAgreement.existsUnique_isRealizedBy K

theorem SingularKnot.degree_eq_ncard_of_isRealizedBy {K : SingularKnot} {C : ChordDiagram}
    (h : C.IsRealizedBy K.toFun) : C.degree = K.doublePoints.ncard :=
  ChordDiagramSymbolAgreement.degree_eq_ncard_of_isRealizedBy h
