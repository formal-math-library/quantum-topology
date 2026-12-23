import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TemperleyLieb.PetalRows
import Canon.Other.Proofs.Lemmas.Skein.Finiteness.ClosureTest.NestedArcs
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.PetalChart

/-!
# The strands of flat petals outside their boxes

A petal meets the first axis in two bundles of legs, just left and just right of its hole. A
strand of it is cut by its box in a stub below the box and an arc above it, which runs over the
hole and down the right leg. The strands above the handlebody are these, turned upside down.

## Main results

* `Canon.BHMVPlanar.disjoint_petalArc`
* `Canon.BHMVPlanar.disjoint_petalStub_petalArc`
-/

noncomputable section

open Set Function Real
open Canon.PlanarMatching (petalSize petalPlace petalEquiv)
open Canon.Skein.Encircling (capCurve capHeight capDepth)
open scoped ContDiff

namespace Canon.BHMVPlanar

variable {g : ℕ}

/-- The centre of a hole of a standard handlebody. -/
def petalCentre (j : Fin g) : ℝ := 3 * ((j : ℝ) + 1)

lemma petalCentre_add_three_le {j j' : Fin g} (h : j < j') : petalCentre j + 3 ≤
    petalCentre j' := by
  have : (j : ℝ) + 1 ≤ j' := by exact_mod_cast (show (j : ℕ) + 1 ≤ j' from h)
  simp only [petalCentre]
  linarith

lemma eq_of_abs_sub_petalCentre_lt {j j' : Fin g} {x : ℝ} (h : |x - petalCentre j| < 3 / 2)
    (h' : |x - petalCentre j'| < 3 / 2) : j = j' := by
  rw [abs_lt] at h h'
  rcases lt_trichotomy j j' with e | e | e
  · linarith [petalCentre_add_three_le e]
  · exact e
  · linarith [petalCentre_add_three_le e]

/-- The first coordinate of a leg: left (`false`) or right (`true`) of its hole. -/
def legX (a : Fin g → ℕ) (j : Fin g) : Bool → Fin (a j) → ℝ
  | false, i => petalCentre j - 5 / 4 + legPos (a j) i
  | true, i => petalCentre j + 1 + legPos (a j) i

/-- The legs of a row of petals on the first axis. -/
def petalRow (a : Fin g → ℕ) (r : Fin (petalSize a)) : ℝ :=
  legX a ((petalEquiv a).symm r).1 ((petalEquiv a).symm r).2.1 ((petalEquiv a).symm r).2.2

@[simp] lemma petalRow_place (a : Fin g → ℕ) (j : Fin g) (s : Bool) (i : Fin (a j)) :
    petalRow a (petalPlace a j s i) = legX a j s i := by
  rw [petalRow, ← PlanarMatching.petalEquiv_apply a ⟨j, s, i⟩, Equiv.symm_apply_apply]

lemma legX_mem (a : Fin g → ℕ) (j : Fin g) (i : Fin (a j)) :
    legX a j false i ∈ Ioo (petalCentre j - 6 / 5) (petalCentre j - 21 / 20) ∧
      legX a j true i ∈ Ioo (petalCentre j + 21 / 20) (petalCentre j + 6 / 5) := by
  have := legPos_mem (a j) i
  simp only [legX, mem_Ioo] at *
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith

lemma strictMono_petalRow (a : Fin g → ℕ) : StrictMono (petalRow a) := by
  intro r r' h
  obtain ⟨j, s, i, rfl⟩ := PlanarMatching.exists_petalPlace a r
  obtain ⟨j', s', i', rfl⟩ := PlanarMatching.exists_petalPlace a r'
  rw [petalRow_place, petalRow_place]
  rcases lt_trichotomy j j' with hj | rfl | hj
  · have := petalCentre_add_three_le hj
    have := legX_mem a j i; have := legX_mem a j' i'
    rcases s <;> rcases s' <;> simp only [mem_Ioo] at * <;> linarith
  · rcases s <;> rcases s'
    · rcases lt_trichotomy i i' with hi | rfl | hi
      · simpa [legX] using legPos_strictMono _ hi
      · exact absurd h (lt_irrefl _)
      · exact absurd h (PlanarMatching.petalPlace_lt a (.inr ⟨rfl, .inr ⟨rfl, hi⟩⟩)).not_gt
    · have := legX_mem a j i; have := legX_mem a j i'
      simp only [mem_Ioo] at *
      linarith
    · exact absurd h (PlanarMatching.petalPlace_lt a (.inr ⟨rfl, .inl rfl⟩)).not_gt
    · rcases lt_trichotomy i i' with hi | rfl | hi
      · simpa [legX] using legPos_strictMono _ hi
      · exact absurd h (lt_irrefl _)
      · exact absurd h (PlanarMatching.petalPlace_lt a (.inr ⟨rfl, .inr ⟨rfl, hi⟩⟩)).not_gt
  · exact absurd h (PlanarMatching.petalPlace_lt a (.inl hj)).not_gt

/-- An increasing change of the levels which keeps the caps of `n` points within three halves of
the row, clear of the holes where they run across. -/
lemma exists_petalProfile (n : ℕ) :
    ∃ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ ∧ (∀ t, 0 < deriv ψ t) ∧ ψ 0 = 0 ∧ ψ 1 = 4 / 5 ∧
      ψ (-1) = -(4 / 5) ∧ ψ 7 = 21 / 20 ∧ ψ (-7) = -(21 / 20) ∧
      ψ (5 * n + 9) = 3 / 2 ∧ ψ (-(5 * n + 9)) = -(3 / 2) := by
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  obtain ⟨ψ, h, h', hv⟩ := exists_increasing_through 6
    ![-(5 * n + 9), -7, -1, 0, 1, 7, 5 * n + 9]
    ![-(3 / 2), -(21 / 20), -(4 / 5), 0, 4 / 5, 21 / 20, 3 / 2]
    (Fin.strictMono_iff_lt_succ.2 fun i => by fin_cases i <;> simp <;> linarith)
    (Fin.strictMono_iff_lt_succ.2 fun i => by fin_cases i <;> simp <;> norm_num)
  exact ⟨ψ, h, h', by simpa using hv 3, by simpa using hv 4, by simpa using hv 2,
    by simpa using hv 5, by simpa using hv 1, by simpa using hv 6, by simpa using hv 0⟩

/-- The change of levels of the caps of `n` points. -/
def petalProfile (n : ℕ) : ℝ → ℝ := (exists_petalProfile n).choose

lemma petalProfile_spec (n : ℕ) :
    ContDiff ℝ ∞ (petalProfile n) ∧ (∀ t, 0 < deriv (petalProfile n) t) ∧ petalProfile n 0 = 0 ∧
      petalProfile n 1 = 4 / 5 ∧ petalProfile n (-1) = -(4 / 5) ∧ petalProfile n 7 = 21 / 20 ∧
      petalProfile n (-7) = -(21 / 20) ∧ petalProfile n (5 * n + 9) = 3 / 2 ∧
      petalProfile n (-(5 * n + 9)) = -(3 / 2) :=
  (exists_petalProfile n).choose_spec

lemma strictMono_petalProfile (n : ℕ) : StrictMono (petalProfile n) :=
  strictMono_of_deriv_pos (petalProfile_spec n).2.1

/-- The plane with the second coordinate changed by the profile of `n` points. -/
def profileMap (n : ℕ) (p : ℝ × ℝ) : ℝ × ℝ := (p.1, petalProfile n p.2)

lemma injective_profileMap (n : ℕ) : Injective (profileMap n) := fun _ _ h =>
  Prod.ext (congrArg Prod.fst h :)
    ((strictMono_petalProfile n).injective (congrArg Prod.snd h :))

lemma contDiff_profileMap (n : ℕ) : ContDiff ℝ ∞ (profileMap n) :=
  contDiff_fst.prodMk ((petalProfile_spec n).1.comp contDiff_snd)

/-- A point of the middle part of a cap over the row lies high over a point between its ends, or
over one of its ends. -/
lemma capCurve_cases {n : ℕ} (x : Fin n → ℝ) {i k : Fin n} (hik : i ≠ k) {t : ℝ}
    (ht : t ∈ Icc (1 / 6 : ℝ) (5 / 6)) :
    (capCurve x 1 i k t).1 ∈ uIcc (x i) (x k) ∧
      (capCurve x 1 i k t).2 ∈ Icc (1 : ℝ) (5 * n + 4) ∧
      ((capCurve x 1 i k t).1 = x i ∨ (capCurve x 1 i k t).1 = x k ∨
        7 ≤ (capCurve x 1 i k t).2) ∧
      ((capCurve x 1 i k t).2 = 1 → (capCurve x 1 i k t).1 = x i ∨
        (capCurve x 1 i k t).1 = x k) := by
  have hd : 5 ≤ capDepth i k := by
    rw [capDepth]
    have h1 : (1 : ℝ) ≤ |(i : ℝ) - k| := by
      rcases lt_or_gt_of_ne hik with h | h
      · have : (i : ℝ) + 1 ≤ k := by exact_mod_cast (show (i : ℕ) + 1 ≤ k from h)
        exact le_abs.2 (.inr (by linarith))
      · have : (k : ℝ) + 1 ≤ i := by exact_mod_cast (show (k : ℕ) + 1 ≤ i from h)
        exact le_abs.2 (.inl (by linarith))
    linarith
  obtain ⟨⟨s0, s1⟩, e0, e1, -⟩ := Skein.Encircling.capTurn_spec t
  obtain ⟨⟨h1, h2⟩, h3⟩ := Skein.Encircling.capHeight_bounds (u := 1 / 6) le_rfl i k
    (by constructor <;> linarith [ht.1, ht.2] : t ∈ Icc (1 / 6 : ℝ) (1 - 1 / 6))
  simp only [capCurve, one_mul]
  refine ⟨?_, ⟨by linarith, h2.le⟩, ?_, fun h => ?_⟩
  · rcases le_total (x i) (x k) with h | h
    · rw [uIcc_of_le h]
      exact ⟨by nlinarith, by nlinarith⟩
    · rw [uIcc_of_ge h]
      exact ⟨by nlinarith, by nlinarith⟩
  · by_cases h4 : t ≤ 4 / 9
    · exact .inl (by rw [e0 h4]; ring)
    by_cases h5 : 5 / 9 ≤ t
    · exact .inr (.inl (by rw [e1 h5]; ring))
    · have := (Skein.Encircling.capHeight_mem_band (capDepth i k) (not_le.1 h4).le
        (not_le.1 h5).le).1
      exact .inr (.inr (by linarith))
  · rcases h3 (h.trans (by norm_num)) with h | h
    · exact .inl (by rw [e0 (by linarith)]; ring)
    · exact .inr (by rw [e1 (by linarith)]; ring)

variable (a : Fin g → ℕ) (j : Fin g) (ε : ℝ)

/-- The level at which the strand of a leg leaves a box, below (`1`) or above (`-1`). -/
def exitLevel (s : ℝ) (i : Fin (a j)) : ℝ := -legPos (a j) i - ε * arctan s

/-- The part of a strand below its box. -/
def petalStub (i : Fin (a j)) : Set (ℝ × ℝ) :=
  {p | p.1 = legX a j false i ∧ p.2 ∈ Icc (-(4 / 5)) (exitLevel a j ε 1 i)}

/-- The cap of a strand over the hole, in the changed levels. -/
def petalCap (i : Fin (a j)) : Set (ℝ × ℝ) :=
  profileMap (petalSize a) '' (capCurve (petalRow a) 1 (petalPlace a j false i)
    (petalPlace a j true i.rev) '' Icc (1 / 6) (5 / 6))

/-- The part of a strand above its box, up over the hole and down the right leg. -/
def petalArc (i : Fin (a j)) : Set (ℝ × ℝ) :=
  {p | p.1 = legX a j false i ∧ p.2 ∈ Icc (exitLevel a j ε (-1) i) (4 / 5)} ∪ petalCap a j i ∪
    {p | p.1 = legX a j true i.rev ∧ p.2 ∈ Icc (-(4 / 5)) (4 / 5)}

variable {a j ε}

lemma exitLevel_mem (hε : |ε| ≤ 1 / 500) (s : ℝ) (i : Fin (a j)) :
    exitLevel a j ε s i ∈ Ioo (-(1 / 4) : ℝ) (-(1 / 25)) := by
  have hm := legPos_mem (a j) i
  have h2 : |arctan s| ≤ 2 := abs_le.2 ⟨by linarith [neg_pi_div_two_lt_arctan s, pi_le_four],
    by linarith [arctan_lt_pi_div_two s, pi_le_four]⟩
  have := abs_le.1 (show |ε * arctan s| ≤ 1 / 250 by
    rw [abs_mul]; nlinarith [abs_nonneg (arctan s), abs_nonneg ε])
  simp only [exitLevel, mem_Ioo] at *
  constructor <;> linarith

lemma petalCap_cases {p : ℝ × ℝ} {i : Fin (a j)} (hp : p ∈ petalCap a j i) :
    p.1 ∈ Icc (legX a j false i) (legX a j true i.rev) ∧ p.2 ∈ Icc (4 / 5 : ℝ) (3 / 2) ∧
      (p.1 = legX a j false i ∨ p.1 = legX a j true i.rev ∨ 21 / 20 ≤ p.2) ∧
      (p.2 = 4 / 5 → p.1 = legX a j false i ∨ p.1 = legX a j true i.rev) := by
  obtain ⟨_, ⟨t, ht, rfl⟩, rfl⟩ := hp
  have hlt : petalPlace a j false i < petalPlace a j true i.rev :=
    PlanarMatching.petalPlace_lt a (.inr ⟨rfl, .inl rfl⟩)
  obtain ⟨h1, h2, h3, h4⟩ := capCurve_cases (petalRow a) hlt.ne ht
  obtain ⟨-, -, -, p1, -, p7, -, pN, -⟩ := petalProfile_spec (petalSize a)
  have hm := strictMono_petalProfile (petalSize a)
  rw [uIcc_of_le ((strictMono_petalRow a hlt).le)] at h1
  simp only [petalRow_place] at h1 h3 h4
  refine ⟨h1, ⟨?_, ?_⟩, h3.imp_right fun h => h.imp_right fun h => by
      rw [← p7]; exact hm.monotone h,
    fun h => h4 (hm.injective (h.trans p1.symm))⟩
  · exact p1 ▸ hm.monotone h2.1
  · exact pN ▸ hm.monotone (h2.2.trans (by linarith))

/-- Where the pieces of a strand lie. -/
lemma mem_petalArc_bounds (hε : |ε| ≤ 1 / 500) {p : ℝ × ℝ} {i : Fin (a j)}
    (hp : p ∈ petalArc a j ε i) :
    |p.1 - petalCentre j| < 6 / 5 ∧ p.2 ∈ Icc (-(4 / 5) : ℝ) (3 / 2) := by
  have hL := (legX_mem a j i).1
  have hR := (legX_mem a j i.rev).2
  have := exitLevel_mem hε (-1) i
  simp only [mem_Ioo] at *
  rw [abs_lt]
  rcases hp with (⟨e, h1, h2⟩ | hp) | ⟨e, h1, h2⟩
  · exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  · obtain ⟨h1, h2, -⟩ := petalCap_cases hp
    exact ⟨⟨by linarith [h1.1], by linarith [h1.2]⟩, by linarith [h2.1], h2.2⟩
  · exact ⟨⟨by linarith, by linarith⟩, h1, by linarith⟩

lemma mem_petalStub_bounds (hε : |ε| ≤ 1 / 500) {p : ℝ × ℝ} {i : Fin (a j)}
    (hp : p ∈ petalStub a j ε i) :
    |p.1 - petalCentre j| < 6 / 5 ∧ p.2 ∈ Icc (-(4 / 5) : ℝ) (-(1 / 25)) := by
  have hL := (legX_mem a j i).1
  have := exitLevel_mem hε 1 i
  obtain ⟨e, h1, h2⟩ := hp
  simp only [mem_Ioo] at *
  rw [abs_lt]
  exact ⟨⟨by linarith, by linarith⟩, h1, by linarith⟩

/-- The stub of a strand is compact, connected and reaches the box and the lower cut. -/
lemma petalStub_spec (hε : |ε| ≤ 1 / 500) (i : Fin (a j)) :
    IsCompact (petalStub a j ε i) ∧ IsConnected (petalStub a j ε i) ∧
      (legX a j false i, -(4 / 5)) ∈ petalStub a j ε i ∧
      (legX a j false i, exitLevel a j ε 1 i) ∈ petalStub a j ε i := by
  have h := exitLevel_mem hε 1 i
  have e : petalStub a j ε i =
      (fun y => (legX a j false i, y)) '' Icc (-(4 / 5)) (exitLevel a j ε 1 i) := by
    ext ⟨x, y⟩
    exact ⟨fun ⟨h1, h2⟩ => ⟨y, h2, Prod.ext h1.symm rfl⟩,
      fun ⟨y', h2, e⟩ => by obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 e; exact ⟨rfl, h2⟩⟩
  refine ⟨e ▸ isCompact_Icc.image (by fun_prop), e ▸ (isConnected_Icc ?_).image _
    (by fun_prop : Continuous _).continuousOn, ⟨rfl, le_rfl, ?_⟩, ⟨rfl, ?_, le_rfl⟩⟩ <;>
  linarith [h.1]

/-- The arc of a strand is compact, connected and reaches the box and the lower cut on the
right. -/
lemma petalArc_spec (hε : |ε| ≤ 1 / 500) (i : Fin (a j)) :
    IsCompact (petalArc a j ε i) ∧ IsConnected (petalArc a j ε i) ∧
      (legX a j false i, exitLevel a j ε (-1) i) ∈ petalArc a j ε i ∧
      (legX a j true i.rev, -(4 / 5)) ∈ petalArc a j ε i := by
  have h := exitLevel_mem hε (-1) i
  simp only [mem_Ioo] at h
  have seg : ∀ x u v : ℝ, u ≤ v → IsCompact {p : ℝ × ℝ | p.1 = x ∧ p.2 ∈ Icc u v} ∧
      IsConnected {p : ℝ × ℝ | p.1 = x ∧ p.2 ∈ Icc u v} := fun x u v huv => by
    have e : {p : ℝ × ℝ | p.1 = x ∧ p.2 ∈ Icc u v} = (fun y => (x, y)) '' Icc u v := by
      ext ⟨x', y⟩
      exact ⟨fun ⟨h1, h2⟩ => ⟨y, h2, Prod.ext h1.symm rfl⟩,
        fun ⟨y', h2, e⟩ => by obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 e; exact ⟨rfl, h2⟩⟩
    exact ⟨e ▸ isCompact_Icc.image (by fun_prop),
      e ▸ (isConnected_Icc huv).image _ (by fun_prop : Continuous _).continuousOn⟩
  have hc : Continuous fun t => profileMap (petalSize a) (capCurve (petalRow a) 1
      (petalPlace a j false i) (petalPlace a j true i.rev) t) :=
    (contDiff_profileMap _).continuous.comp (Skein.Encircling.contDiff_capCurve _ _ _ _).continuous
  have hcap : IsCompact (petalCap a j i) ∧ IsConnected (petalCap a j i) := by
    rw [petalCap, image_image]
    exact ⟨isCompact_Icc.image hc, (isConnected_Icc (by norm_num)).image _ hc.continuousOn⟩
  have hend : ∀ t : ℝ, t = 1 / 6 ∨ t = 1 - 1 / 6 → t ∈ Icc (1 / 6 : ℝ) (5 / 6) := fun t h => by
    rcases h with rfl | rfl <;> constructor <;> norm_num
  have hc1 : (legX a j false i, (4 / 5 : ℝ)) ∈ petalCap a j i := by
    refine ⟨_, ⟨1 / 6, hend _ (.inl rfl), rfl⟩, ?_⟩
    rw [(Skein.Encircling.capCurve_cut _ _ _ _ (by norm_num)).1]
    norm_num [profileMap, (petalProfile_spec (petalSize a)).2.2.2.1]
  have hc2 : (legX a j true i.rev, (4 / 5 : ℝ)) ∈ petalCap a j i := by
    refine ⟨_, ⟨1 - 1 / 6, hend _ (.inr rfl), rfl⟩, ?_⟩
    rw [(Skein.Encircling.capCurve_cut _ _ _ _ (by norm_num)).2]
    norm_num [profileMap, (petalProfile_spec (petalSize a)).2.2.2.1]
  obtain ⟨s1, s1'⟩ := seg (legX a j false i) (exitLevel a j ε (-1) i) (4 / 5) (by linarith)
  obtain ⟨s2, s2'⟩ := seg (legX a j true i.rev) (-(4 / 5)) (4 / 5) (by norm_num)
  exact ⟨(s1.union hcap.1).union s2,
    IsConnected.union ⟨_, .inr hc2, ⟨rfl, by norm_num, le_rfl⟩⟩
      (IsConnected.union ⟨_, ⟨rfl, by linarith, le_rfl⟩, hc1⟩ s1' hcap.2) s2',
    .inl (.inl ⟨rfl, le_rfl, by linarith⟩), .inr ⟨rfl, le_rfl, by norm_num⟩⟩

/-- The arcs of different strands of a petal are disjoint. -/
theorem disjoint_petalArc {i i' : Fin (a j)} (h : i ≠ i') :
    Disjoint (petalArc a j ε i) (petalArc a j ε i') := by
  have hinj : Injective (legX a j false) := fun _ _ e =>
    (legPos_strictMono (a j)).injective (by simpa [legX] using e)
  have hinj' : Injective fun i : Fin (a j) => legX a j true i.rev := fun _ _ e =>
    Fin.rev_injective ((legPos_strictMono (a j)).injective (by simpa [legX] using e))
  have hne : ∀ k k', legX a j false k ≠ legX a j true k' := fun k k' => by
    have := (legX_mem a j k).1; have := (legX_mem a j k').2
    simp only [mem_Ioo] at *
    intro e
    linarith
  have segcap : ∀ {k k' : Fin (a j)}, k ≠ k' → ∀ {p : ℝ × ℝ}, p ∈ petalCap a j k → p.2 ≤ 4 / 5 →
      p.1 ≠ legX a j false k' ∧ p.1 ≠ legX a j true k'.rev := fun {k k'} hk {p} hp hle => by
    obtain ⟨-, h2, -, h4⟩ := petalCap_cases hp
    rcases h4 (le_antisymm hle h2.1) with e | e <;> rw [e]
    · exact ⟨hinj.ne hk, hne _ _⟩
    · exact ⟨(hne _ _).symm, hinj'.ne hk⟩
  rw [Set.disjoint_left]
  rintro p ((hp | hp) | hp) ((hp' | hp') | hp')
  · exact hinj.ne h (hp.1.symm.trans hp'.1)
  · exact (segcap h.symm hp' hp.2.2).1 hp.1
  · exact hne _ _ (hp.1.symm.trans hp'.1)
  · exact (segcap h hp hp'.2.2).1 hp'.1
  · obtain ⟨_, ⟨t, ht, rfl⟩, rfl⟩ := hp
    obtain ⟨_, ⟨t', ht', rfl⟩, e⟩ := hp'
    have e' := injective_profileMap _ e
    have hn : ∀ k, PlanarMatching.rowMap (PlanarMatching.petalNest a) (petalPlace a j false k) =
        petalPlace a j true k.rev := PlanarMatching.rowMap_petalNest a j false
    rw [← hn, ← hn] at e'
    rcases Skein.Encircling.capCurve_inj (strictMono_petalRow a) one_ne_zero _ e' with
      ⟨h', -⟩ | ⟨h', -⟩
    · exact h (PlanarMatching.petalPlace_inj a h').2
    · rw [PlanarMatching.rowMap_petalNest] at h'
      exact Bool.noConfusion (PlanarMatching.petalPlace_inj a h').1
  · exact (segcap h hp hp'.2.2).2 hp'.1
  · exact hne _ _ (hp'.1.symm.trans hp.1)
  · exact (segcap h.symm hp' hp.2.2).2 hp.1
  · exact hinj'.ne h (hp.1.symm.trans hp'.1)

/-- Stubs are disjoint from arcs. -/
theorem disjoint_petalStub_petalArc (hε : 0 < ε) (hε' : ε ≤ 1 / 500) (i i' : Fin (a j)) :
    Disjoint (petalStub a j ε i) (petalArc a j ε i') := by
  have h1 := exitLevel_mem (show |ε| ≤ 1 / 500 by rwa [abs_of_pos hε]) 1 i
  simp only [mem_Ioo] at h1
  rw [Set.disjoint_left]
  rintro p ⟨e, -, hp2⟩ ((⟨e', hp3, -⟩ | hp') | ⟨e', -, -⟩)
  · obtain rfl : i = i' := (legPos_strictMono (a j)).injective (by
      simpa [legX] using e.symm.trans e')
    have hlt : ε * arctan (-1) < ε * arctan 1 :=
      mul_lt_mul_of_pos_left (arctan_strictMono (by norm_num)) hε
    simp only [exitLevel] at hp2 hp3
    linarith
  · linarith [(petalCap_cases hp').2.1.1]
  · have := (legX_mem a j i).1; have := (legX_mem a j i'.rev).2
    simp only [mem_Ioo] at *
    linarith [e.symm.trans e']

/-- Stubs of different strands are disjoint. -/
theorem disjoint_petalStub {i i' : Fin (a j)} (h : i ≠ i') :
    Disjoint (petalStub a j ε i) (petalStub a j ε i') :=
  Set.disjoint_left.2 fun _ hp hp' => h ((legPos_strictMono (a j)).injective (by
    simpa [legX] using hp.1.symm.trans hp'.1))

end Canon.BHMVPlanar

end
