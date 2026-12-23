import Canon.Other.Proofs.Lemmas.Skein.RibbonTangle.SweepCurve
import Mathlib.Analysis.Calculus.Darboux
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# The monotone pieces of a tangle

When the height of a tangle has finitely many stationary parameters, these and the ends of the
arcs cut the strands into finitely many pieces on each of which the height is strictly monotone,
so that each piece is a graph over an interval of heights.
-/

noncomputable section

open Set
open scoped Manifold ContDiff

namespace Canon.Skein.RibbonTangle

universe u v

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}
  {G : Tangle κ Coupon}

/-- A parameter at which a monotone piece ends: a stationary height or an end of an arc. -/
def IsCut (G : Tangle κ Coupon) (e : G.Strand) (t : ℝ) : Prop :=
  t ∈ G.domain e ∧ (speed G e t 1 = 0 ∨ ∃ i, e = Sum.inr i ∧ (t = 0 ∨ t = 1))

/-- A monotone piece: two cuts without a cut between them, the first at a standard parameter. -/
structure Piece (G : Tangle κ Coupon) where
  /-- The strand of the piece. -/
  strand : G.Strand
  /-- The first parameter. -/
  start : ℝ
  /-- The last parameter. -/
  stop : ℝ
  start_mem : start ∈ paramSet G strand
  start_lt_stop : start < stop
  isCut_start : IsCut G strand start
  isCut_stop : IsCut G strand stop
  not_isCut : ∀ u ∈ Ioo start stop, ¬IsCut G strand u

/-- For a closed strand the cuts repeat after every integer. -/
lemma IsCut.add_int {i : Fin G.numLoops} {t : ℝ} (h : IsCut G (Sum.inl i) t) (k : ℤ) :
    IsCut G (Sum.inl i) (t + k) := by
  refine ⟨mem_univ _, .inl ?_⟩
  rw [speed_add_int]
  exact h.2.resolve_right fun ⟨j, hj, _⟩ => nomatch hj

/-- The cuts at standard parameters are finitely many. -/
lemma finite_cuts (hfin : {a | IsCriticalPoint G a}.Finite) :
    {a : G.Strand × ℝ | a.2 ∈ paramSet G a.1 ∧ IsCut G a.1 a.2}.Finite := by
  refine (hfin.union (finite_range fun q : Fin G.numEdges × Fin 2 =>
    ((Sum.inr q.1 : G.Strand), ((q.2 : ℕ) : ℝ)))).subset ?_
  rintro ⟨e, t⟩ ⟨hp, -, hs | ⟨i, he, ht⟩⟩
  · exact .inl ⟨hp, hs⟩
  · change e = _ at he
    subst he
    rcases ht with ht | ht
    · exact .inr ⟨(i, 0), Prod.ext rfl (by simpa using ht.symm)⟩
    · exact .inr ⟨(i, 1), Prod.ext rfl (by simpa using ht.symm)⟩

/-- A bounded set of parameters holds finitely many cuts. -/
lemma finite_cuts_inter (hfin : {a | IsCriticalPoint G a}.Finite) (e : G.Strand) (a b : ℝ) :
    {t | IsCut G e t ∧ t ∈ Icc a b}.Finite := by
  have h0 : {t | t ∈ paramSet G e ∧ IsCut G e t}.Finite :=
    (finite_cuts hfin).preimage (f := fun t => (e, t)) fun x _ y _ h => congrArg Prod.snd h
  rcases e with i | i
  · refine ((h0.prod (finite_Icc (⌊a⌋) ⌊b⌋)).image fun p : ℝ × ℤ => p.1 + p.2).subset ?_
    rintro t ⟨ht, hta, htb⟩
    refine ⟨(Int.fract t, ⌊t⌋), ⟨⟨⟨Int.fract_nonneg t, Int.fract_lt_one t⟩, ?_⟩,
      Int.floor_mono hta, Int.floor_mono htb⟩, Int.fract_add_floor t⟩
    rw [show Int.fract t = t + ((-⌊t⌋ : ℤ) : ℝ) by rw [Int.fract]; push_cast; ring]
    exact ht.add_int _
  · exact h0.subset fun t ht => ⟨ht.1.1, ht.1⟩

/-- A closed strand has a stationary height. -/
lemma exists_isCut_loop (i : Fin G.numLoops) : ∃ t, IsCut G (Sum.inl i) t := by
  have hc : Continuous fun u => G.curve (Sum.inl i) u 1 :=
    continuousOn_univ.1 (continuousOn_coord G (Sum.inl i) 1)
  obtain ⟨t, -, ht⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 (zero_le_one (α := ℝ)))
    hc.continuousOn
  have hmax : IsLocalMax (fun u => G.curve (Sum.inl i) u 1) t := Filter.Eventually.of_forall
    fun u => by
      have h := ht (show Int.fract u ∈ Icc (0 : ℝ) 1 from
        ⟨Int.fract_nonneg u, (Int.fract_lt_one u).le⟩)
      change G.curve (Sum.inl i) (Int.fract u) 1 ≤ G.curve (Sum.inl i) t 1 at h
      rwa [show Int.fract u = u + ((-⌊u⌋ : ℤ) : ℝ) by rw [Int.fract]; push_cast; ring,
        curve_add_int] at h
  exact ⟨t, mem_univ _, .inl (hmax.hasDerivAt_eq_zero (hasDerivWithinAt_univ.1
    (hasDerivWithinAt_coord G (Sum.inl i) 1 (mem_univ _))))⟩

/-- A cut after a parameter. -/
lemma exists_isCut_gt (e : G.Strand) {t : ℝ} (ht : t ∈ G.domain e)
    (h1 : ∀ i, e = Sum.inr i → t < 1) : ∃ b, IsCut G e b ∧ t < b := by
  rcases e with i | i
  · obtain ⟨c, hc⟩ := exists_isCut_loop i
    refine ⟨c + ((⌊t - c⌋ + 1 : ℤ) : ℝ), hc.add_int _, ?_⟩
    have := Int.lt_floor_add_one (t - c)
    push_cast
    linarith
  · exact ⟨1, ⟨⟨zero_le_one, le_rfl⟩, .inr ⟨i, rfl, .inr rfl⟩⟩, h1 i rfl⟩

/-- The next cut after a parameter. -/
lemma exists_next_cut (hfin : {a | IsCriticalPoint G a}.Finite) (e : G.Strand) {t : ℝ}
    (ht : t ∈ G.domain e) (h1 : ∀ i, e = Sum.inr i → t < 1) :
    ∃ b, IsCut G e b ∧ t < b ∧ ∀ u ∈ Ioo t b, ¬IsCut G e u := by
  obtain ⟨b₀, hb₀, htb⟩ := exists_isCut_gt e ht h1
  obtain ⟨b, ⟨hbc, hb⟩, hmin⟩ := Set.exists_min_image {u | IsCut G e u ∧ u ∈ Ioc t b₀} id
    ((finite_cuts_inter hfin e t b₀).subset fun u hu => ⟨hu.1, hu.2.1.le, hu.2.2⟩)
    ⟨b₀, hb₀, htb, le_rfl⟩
  exact ⟨b, hbc, hb.1, fun u hu hc =>
    not_le_of_gt hu.2 (hmin u ⟨hc, hu.1, hu.2.le.trans hb.2⟩)⟩

/-- A cut before a parameter. -/
lemma exists_prev_cut (hfin : {a | IsCriticalPoint G a}.Finite) (e : G.Strand) {t : ℝ}
    (ht : t ∈ G.domain e) (h0 : ∀ i, e = Sum.inr i → 0 < t) :
    ∃ a, IsCut G e a ∧ a < t ∧ ∀ u ∈ Ioo a t, ¬IsCut G e u := by
  obtain ⟨a₀, ha₀, hat⟩ : ∃ a, IsCut G e a ∧ a < t := by
    rcases e with i | i
    · obtain ⟨c, hc⟩ := exists_isCut_loop i
      refine ⟨c + ((⌊t - c⌋ - 1 : ℤ) : ℝ), hc.add_int _, ?_⟩
      have := Int.floor_le (t - c)
      push_cast
      linarith
    · exact ⟨0, ⟨⟨le_rfl, zero_le_one⟩, .inr ⟨i, rfl, .inl rfl⟩⟩, h0 i rfl⟩
  obtain ⟨a, ⟨hac, ha⟩, hmax⟩ := Set.exists_max_image {u | IsCut G e u ∧ u ∈ Ico a₀ t} id
    ((finite_cuts_inter hfin e a₀ t).subset fun u hu => ⟨hu.1, hu.2.1, hu.2.2.le⟩)
    ⟨a₀, ha₀, le_rfl, hat⟩
  exact ⟨a, hac, ha.2, fun u hu hc =>
    not_le_of_gt hu.1 (hmax u ⟨hc, ha.1.trans hu.1.le, hu.2⟩)⟩

namespace Piece

variable (p : Piece G)

/-- The parameters of a piece are parameters of its strand. -/
lemma mem_domain {u : ℝ} (hu : u ∈ Icc p.start p.stop) : u ∈ G.domain p.strand := by
  have h1 := paramSet_subset G _ p.start_mem
  have h2 := p.isCut_stop.1
  generalize p.strand = e at h1 h2
  rcases e with i | i
  exacts [mem_univ _, ⟨h1.1.trans hu.1, hu.2.trans h2.2⟩]

/-- There are finitely many pieces. -/
lemma finite (hfin : {a | IsCriticalPoint G a}.Finite) : Finite (Piece G) := by
  have := (finite_cuts hfin).to_subtype
  refine Finite.of_injective (β := ↥{a : G.Strand × ℝ | a.2 ∈ paramSet G a.1 ∧ IsCut G a.1 a.2})
    (fun p => ⟨(p.strand, p.start), p.start_mem, p.isCut_start⟩) ?_
  rintro ⟨e, a, b, ha, hab, hca, hcb, hn⟩ ⟨e', a', b', ha', hab', hca', hcb', hn'⟩ h
  obtain ⟨rfl, rfl⟩ : e = e' ∧ a = a' := by simpa using h
  obtain rfl : b = b' := le_antisymm (le_of_not_gt fun hlt => hn b' ⟨hab', hlt⟩ hcb')
    (le_of_not_gt fun hlt => hn' b ⟨hab, hlt⟩ hcb)
  rfl

/-- The height along a piece. -/
def height (u : ℝ) : ℝ := G.curve p.strand u 1

/-- The height along a piece is continuous. -/
lemma continuousOn_height : ContinuousOn p.height (Icc p.start p.stop) :=
  (continuousOn_coord G p.strand 1).mono fun _ => p.mem_domain

/-- Between the ends of a piece the height is not stationary. -/
lemma speed_ne_zero {u : ℝ} (hu : u ∈ Ioo p.start p.stop) : speed G p.strand u 1 ≠ 0 := fun h =>
  p.not_isCut u hu ⟨p.mem_domain (Ioo_subset_Icc_self hu), .inl h⟩

/-- The derivative of the height between the ends of a piece. -/
lemma hasDerivAt_height {u : ℝ} (hu : u ∈ Ioo p.start p.stop) :
    HasDerivAt p.height (speed G p.strand u 1) u :=
  ((hasDerivWithinAt_coord G p.strand 1 (p.mem_domain (Ioo_subset_Icc_self hu))).mono
    fun _ => p.mem_domain).hasDerivAt (Icc_mem_nhds hu.1 hu.2)

/-- The speed keeps one sign on a piece, and the height is monotone accordingly. -/
lemma monotone_cases :
    (StrictMonoOn p.height (Icc p.start p.stop) ∧
        ∀ u ∈ Ioo p.start p.stop, 0 < speed G p.strand u 1) ∨
      (StrictAntiOn p.height (Icc p.start p.stop) ∧
        ∀ u ∈ Ioo p.start p.stop, speed G p.strand u 1 < 0) := by
  have hd : ∀ u ∈ Ioo p.start p.stop, deriv p.height u = speed G p.strand u 1 :=
    fun u hu => (p.hasDerivAt_height hu).deriv
  rcases hasDerivWithinAt_forall_lt_or_forall_gt_of_forall_ne (convex_Ioo p.start p.stop)
    (fun u hu => (p.hasDerivAt_height hu).hasDerivWithinAt)
    (fun u hu => p.speed_ne_zero hu) with h | h
  · refine .inr ⟨strictAntiOn_of_deriv_neg (convex_Icc _ _) p.continuousOn_height fun u hu => ?_, h⟩
    rw [interior_Icc] at hu
    rw [hd u hu]
    exact h u hu
  · refine .inl ⟨strictMonoOn_of_deriv_pos (convex_Icc _ _) p.continuousOn_height fun u hu => ?_, h⟩
    rw [interior_Icc] at hu
    rw [hd u hu]
    exact h u hu

/-- The height along a piece is injective. -/
lemma injOn_height : InjOn p.height (Icc p.start p.stop) :=
  p.monotone_cases.elim (fun h => h.1.injOn) fun h => h.1.injOn

/-- The piece runs upwards. -/
def rises : Bool := decide (p.height p.start < p.height p.stop)

/-- The colour and the direction of a piece. -/
def ending : TangleEnd κ := (G.strandColour p.strand, p.rises)

/-- The height rises exactly on an upward piece. -/
lemma sign_speed {u : ℝ} (hu : u ∈ Ioo p.start p.stop) :
    bif p.rises then 0 < speed G p.strand u 1 else speed G p.strand u 1 < 0 := by
  have hs := left_mem_Icc.2 p.start_lt_stop.le
  have he := right_mem_Icc.2 p.start_lt_stop.le
  rcases p.monotone_cases with ⟨hm, h⟩ | ⟨hm, h⟩
  · have := hm hs he p.start_lt_stop
    simpa [rises, this] using h u hu
  · have := hm hs he p.start_lt_stop
    simpa [rises, this.le.not_gt] using h u hu

/-- The lowest height of a piece. -/
def lo : ℝ := min (p.height p.start) (p.height p.stop)

/-- The highest height of a piece. -/
def hi : ℝ := max (p.height p.start) (p.height p.stop)

/-- A piece covers an interval of positive length. -/
lemma lo_lt_hi : p.lo < p.hi :=
  min_lt_max.2 fun h => p.start_lt_stop.ne
    (p.injOn_height (left_mem_Icc.2 p.start_lt_stop.le) (right_mem_Icc.2 p.start_lt_stop.le) h)

/-- The heights of a piece fill its interval. -/
lemma image_height : p.height '' Icc p.start p.stop = Icc p.lo p.hi := by
  refine Set.Subset.antisymm ?_ (intermediate_value_uIcc ?_ |>.trans ?_)
  · rintro _ ⟨u, hu, rfl⟩
    rcases p.monotone_cases with ⟨hm, -⟩ | ⟨hm, -⟩
    · exact ⟨(min_le_left _ _).trans (hm.monotoneOn (left_mem_Icc.2 p.start_lt_stop.le) hu hu.1),
        (hm.monotoneOn hu (right_mem_Icc.2 p.start_lt_stop.le) hu.2).trans (le_max_right _ _)⟩
    · exact ⟨(min_le_right _ _).trans (hm.antitoneOn hu (right_mem_Icc.2 p.start_lt_stop.le) hu.2),
        (hm.antitoneOn (left_mem_Icc.2 p.start_lt_stop.le) hu hu.1).trans (le_max_left _ _)⟩
  · rw [uIcc_of_le p.start_lt_stop.le]
    exact p.continuousOn_height
  · rw [uIcc_of_le p.start_lt_stop.le]

/-- The parameter of a piece at a height. -/
def param (y : ℝ) : ℝ := Function.invFunOn p.height (Icc p.start p.stop) y

/-- The parameter lies on the piece. -/
lemma param_mem {y : ℝ} (hy : y ∈ Icc p.lo p.hi) : p.param y ∈ Icc p.start p.stop :=
  Function.invFunOn_mem (p.image_height.ge hy)

/-- The parameter has the height. -/
lemma height_param {y : ℝ} (hy : y ∈ Icc p.lo p.hi) : p.height (p.param y) = y :=
  Function.invFunOn_eq (p.image_height.ge hy)

/-- The parameter of a height on the piece. -/
lemma param_height {u : ℝ} (hu : u ∈ Icc p.start p.stop) : p.param (p.height u) = u :=
  p.injOn_height (Function.invFunOn_mem ⟨u, hu, rfl⟩) hu (Function.invFunOn_eq ⟨u, hu, rfl⟩)

/-- The height of a parameter lies in the interval of the piece. -/
lemma height_mem {u : ℝ} (hu : u ∈ Icc p.start p.stop) : p.height u ∈ Icc p.lo p.hi :=
  p.image_height.le ⟨u, hu, rfl⟩

/-- An inner height has an inner parameter. -/
lemma param_mem_Ioo {y : ℝ} (hy : y ∈ Ioo p.lo p.hi) : p.param y ∈ Ioo p.start p.stop := by
  have h := p.param_mem (Ioo_subset_Icc_self hy)
  have e := p.height_param (Ioo_subset_Icc_self hy)
  refine ⟨h.1.lt_of_ne fun h' => ?_, h.2.lt_of_ne fun h' => ?_⟩
  · rw [← h'] at e
    rcases min_choice (p.height p.start) (p.height p.stop) with hl | hl <;>
      rcases max_choice (p.height p.start) (p.height p.stop) with hh | hh <;>
      simp only [lo, hi, hl, hh] at hy <;> linarith [hy.1, hy.2]
  · rw [h'] at e
    rcases min_choice (p.height p.start) (p.height p.stop) with hl | hl <;>
      rcases max_choice (p.height p.start) (p.height p.stop) with hh | hh <;>
      simp only [lo, hi, hl, hh] at hy <;> linarith [hy.1, hy.2]

/-- The parameter depends continuously on the height. -/
lemma continuousOn_param : ContinuousOn p.param (Icc p.lo p.hi) := by
  refine continuousOn_iff_isClosed.2 fun C hC =>
    ⟨p.height '' (Icc p.start p.stop ∩ C),
      ((isCompact_Icc.inter_right hC).image_of_continuousOn
        (p.continuousOn_height.mono inter_subset_left)).isClosed, ?_⟩
  ext y
  constructor
  · rintro ⟨hy, hI⟩
    exact ⟨⟨_, ⟨p.param_mem hI, hy⟩, p.height_param hI⟩, hI⟩
  · rintro ⟨⟨u, ⟨hu, hC'⟩, rfl⟩, hI⟩
    exact ⟨by show p.param (p.height u) ∈ C; rwa [p.param_height hu], hI⟩

/-- The point of a piece at a height. -/
def point (y : ℝ) : Space := G.curve p.strand (p.param y)

/-- The point at a height has that height. -/
lemma point_one {y : ℝ} (hy : y ∈ Icc p.lo p.hi) : p.point y 1 = y := p.height_param hy

/-- The points of a piece depend continuously on the height. -/
lemma continuousOn_point : ContinuousOn p.point (Icc p.lo p.hi) :=
  (continuousOn_curve G p.strand).comp p.continuousOn_param fun _ hy =>
    p.mem_domain (p.param_mem hy)

/-- The points of a piece are points of the ribbons. -/
lemma point_mem {y : ℝ} (hy : y ∈ Icc p.lo p.hi) :
    p.point y ∈ (RibbonPicture.ofGraph G).ribbonSet := by
  obtain ⟨t, ht, -, hc, -⟩ := exists_paramSet G p.strand (p.mem_domain (p.param_mem hy))
  exact (mem_ribbonSet_iff G).2 ⟨_, t, ht, hc⟩

/-- A parameter shifted by an integer to a standard one lies on a piece. -/
lemma exists_mem (hfin : {a | IsCriticalPoint G a}.Finite) (e : G.Strand) {t : ℝ}
    (ht : t ∈ paramSet G e) :
    ∃ (p : Piece G) (k : ℤ), p.strand = e ∧ t + k ∈ Icc p.start p.stop ∧
      G.curve e (t + k) = G.curve e t := by
  have hd := paramSet_subset G e ht
  by_cases htop : ∃ i, e = Sum.inr i ∧ t = 1
  · obtain ⟨i, rfl, rfl⟩ := htop
    obtain ⟨a, hac, hat, hn⟩ := exists_prev_cut hfin (Sum.inr i) hd fun _ _ => zero_lt_one
    exact ⟨⟨Sum.inr i, a, 1, hac.1, hat, hac, ⟨hd, .inr ⟨i, rfl, .inr rfl⟩⟩, hn⟩, 0, rfl,
      by simp [hat.le], by simp⟩
  have h1 : ∀ i, e = Sum.inr i → t < 1 := fun i hi => by
    subst hi
    exact ht.2.lt_of_ne fun h => htop ⟨i, rfl, h⟩
  obtain ⟨b, hbc, htb, hn⟩ := exists_next_cut hfin e hd h1
  by_cases hcut : IsCut G e t
  · exact ⟨⟨e, t, b, ht, htb, hcut, hbc, hn⟩, 0, rfl, by simp [htb.le], by simp⟩
  have h0 : ∀ i, e = Sum.inr i → 0 < t := fun i hi => by
    subst hi
    exact ht.1.lt_of_ne fun h => hcut ⟨hd, .inr ⟨i, rfl, .inl h.symm⟩⟩
  obtain ⟨a, hac, hat, hn'⟩ := exists_prev_cut hfin e hd h0
  have hall : ∀ u ∈ Ioo a b, ¬IsCut G e u := fun u hu => by
    rcases lt_trichotomy u t with h | rfl | h
    exacts [hn' u ⟨hu.1, h⟩, hcut, hn u ⟨h, hu.2⟩]
  rcases e with i | i
  · refine ⟨⟨Sum.inl i, a + ((-⌊a⌋ : ℤ) : ℝ), b + ((-⌊a⌋ : ℤ) : ℝ), ⟨?_, ?_⟩,
      by linarith, hac.add_int _, hbc.add_int _, fun u hu hc => ?_⟩, -⌊a⌋, rfl,
      ⟨by simp; linarith, by simp; linarith⟩, curve_add_int G i t _⟩
    · push_cast
      linarith [Int.floor_le a]
    · push_cast
      linarith [Int.lt_floor_add_one a]
    · have := hc.add_int ⌊a⌋
      refine hall (u + (⌊a⌋ : ℝ)) ⟨?_, ?_⟩ this <;> push_cast at hu <;> linarith [hu.1, hu.2]
  · exact ⟨⟨Sum.inr i, a, b, hac.1, hat.trans htb, hac, hbc, hall⟩, 0, rfl,
      by simp [hat.le, htb.le], by simp⟩

/-- The pieces cover the ribbons. -/
lemma ribbonSet_eq (hfin : {a | IsCriticalPoint G a}.Finite) :
    (RibbonPicture.ofGraph G).ribbonSet = ⋃ p : Piece G, p.point '' Icc p.lo p.hi := by
  refine Set.Subset.antisymm (fun z hz => ?_) (iUnion_subset fun p => ?_)
  · obtain ⟨e, t, ht, rfl⟩ := (mem_ribbonSet_iff G).1 hz
    obtain ⟨p, k, rfl, hk, hc⟩ := exists_mem hfin e ht
    refine mem_iUnion.2 ⟨p, _, p.height_mem hk, ?_⟩
    rw [point, p.param_height hk, hc]
  · rintro _ ⟨y, hy, rfl⟩
    exact p.point_mem hy

/-- The decorated points over an inner point of a piece have its colour and direction. -/
lemma label {d : RibbonPoint κ (𝓡 3) Space} (hd : d ∈ (RibbonPicture.ofGraph G).ribbons) {y : ℝ}
    (hy : y ∈ Icc p.lo p.hi) (hz : d.framed.proj = p.point y)
    (hs : bif p.rises then 0 < speed G p.strand (p.param y) 1
      else speed G p.strand (p.param y) 1 < 0) :
    d.colour = p.ending.1 ∧
      bif p.ending.2 then 0 < coord 1 d.direction else coord 1 d.direction < 0 := by
  obtain ⟨e, t, ht, r, hr, -, hc, hv, hcol⟩ := exists_of_mem_ribbons G hd
  obtain ⟨t₀, ht₀, -, hc₀, hsp, -⟩ :=
    exists_paramSet G p.strand (p.mem_domain (p.param_mem hy))
  obtain ⟨rfl, rfl⟩ := curve_injOn G ht ht₀ (by rw [hc₀, ← hc]; exact hz)
  refine ⟨hcol, ?_⟩
  show bif p.rises then _ else _
  rw [hv, hsp]
  cases h : p.rises <;> simp only [h, cond_true, cond_false] at hs ⊢
  exacts [mul_neg_of_pos_of_neg hr hs, mul_pos hr hs]

/-- The decorated points over inner heights of a piece have its colour and direction. -/
lemma label_of_mem_Ioo {d : RibbonPoint κ (𝓡 3) Space}
    (hd : d ∈ (RibbonPicture.ofGraph G).ribbons) {y : ℝ} (hy : y ∈ Ioo p.lo p.hi)
    (hz : d.framed.proj = p.point y) :
    d.colour = p.ending.1 ∧
      bif p.ending.2 then 0 < coord 1 d.direction else coord 1 d.direction < 0 :=
  p.label hd (Ioo_subset_Icc_self hy) hz (p.sign_speed (p.param_mem_Ioo hy))

/-- An inner parameter of a piece is on no other piece. -/
lemma eq_of_curve_eq {p q : Piece G} {u u' : ℝ} (hu : u ∈ Ioo p.start p.stop)
    (hu' : u' ∈ Icc q.start q.stop) (h : G.curve p.strand u = G.curve q.strand u') : p = q := by
  obtain ⟨t, ht, -, hc, -, k, hk⟩ :=
    exists_paramSet G p.strand (p.mem_domain (Ioo_subset_Icc_self hu))
  obtain ⟨t', ht', -, hc', -, k', hk'⟩ := exists_paramSet G q.strand (q.mem_domain hu')
  obtain ⟨he, htt⟩ := curve_injOn G ht ht' (by rw [hc, hc', h])
  obtain ⟨e, a, b, ha, hab, hca, hcb, hn⟩ := p
  obtain ⟨e', a', b', ha', hab', hca', hcb', hn'⟩ := q
  change e = e' at he
  subst he
  dsimp only at *
  have hz : (u' : ℝ) = u + ((k - k' : ℤ) : ℝ) := by push_cast; linarith
  obtain ⟨hA, hB, hN⟩ : IsCut G e (a + ((k - k' : ℤ) : ℝ)) ∧
      IsCut G e (b + ((k - k' : ℤ) : ℝ)) ∧
      ∀ v ∈ Ioo (a + ((k - k' : ℤ) : ℝ)) (b + ((k - k' : ℤ) : ℝ)), ¬IsCut G e v := by
    rcases e with i | i
    · refine ⟨hca.add_int _, hcb.add_int _, fun v hv hc => hn (v + ((k' - k : ℤ) : ℝ)) ?_
        (hc.add_int _)⟩
      push_cast at hv ⊢
      constructor <;> linarith [hv.1, hv.2]
    · have huu : u = u' :=
        congrArg Prod.snd (G.injOn_edge (x₁ := (i, u)) (x₂ := (i, u'))
          ⟨hca.1.1.trans hu.1.le, hu.2.le.trans hcb.1.2⟩
          ⟨hca'.1.1.trans hu'.1, hu'.2.trans hcb'.1.2⟩ h)
      rw [show ((k - k' : ℤ) : ℝ) = 0 by linarith]
      simp only [add_zero]
      exact ⟨hca, hcb, fun v hv => hn v hv⟩
  set c : ℝ := ((k - k' : ℤ) : ℝ) with hcdef
  have hI : u' ∈ Ioo (a + c) (b + c) := by constructor <;> linarith [hu.1, hu.2]
  have h' : u' ∈ Ioo a' b' :=
    ⟨hu'.1.lt_of_ne fun e' => hN u' hI (e' ▸ hca'),
      hu'.2.lt_of_ne fun e' => hN u' hI (e' ▸ hcb')⟩
  have ea : a' = a + c := by
    rcases lt_trichotomy a' (a + c) with hl | he | hl
    · exact absurd hA (hn' _ ⟨hl, hI.1.trans h'.2⟩)
    · exact he
    · exact absurd hca' (hN _ ⟨hl, h'.1.trans hI.2⟩)
  have eb : b' = b + c := by
    rcases lt_trichotomy b' (b + c) with hl | he | hl
    · exact absurd hcb' (hN _ ⟨hI.1.trans h'.2, hl⟩)
    · exact he
    · exact absurd hB (hn' _ ⟨h'.1.trans hI.2, hl⟩)
  have h0 : c = 0 := by
    rcases e with i | i
    · obtain ⟨h1, h2⟩ := ha
      obtain ⟨h3, h4⟩ := ha'
      have hlo : -1 < k - k' := by
        have : ((-1 : ℤ) : ℝ) < ((k - k' : ℤ) : ℝ) := by push_cast at hcdef ⊢; linarith
        exact_mod_cast this
      have hhi : k - k' < 1 := by
        have : ((k - k' : ℤ) : ℝ) < ((1 : ℤ) : ℝ) := by push_cast at hcdef ⊢; linarith
        exact_mod_cast this
      rw [hcdef, show k - k' = 0 by omega, Int.cast_zero]
    · have huu : u = u' :=
        congrArg Prod.snd (G.injOn_edge (x₁ := (i, u)) (x₂ := (i, u'))
          ⟨hca.1.1.trans hu.1.le, hu.2.le.trans hcb.1.2⟩
          ⟨hca'.1.1.trans hu'.1, hu'.2.trans hcb'.1.2⟩ h)
      linarith
  obtain rfl : a' = a := by linarith
  obtain rfl : b' = b := by linarith
  rfl

end Piece

end Canon.Skein.RibbonTangle

end
