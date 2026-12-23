import Canon.Topology.Knot.Polynomial.SkeinRelations
import Canon.Topology.Knot.Polynomial.Existence.Code


open Set

namespace Khovanov.PlaneDiagram

variable {D : PlaneDiagram}

variable (D) in
def Pass : Type :=
  {p : Fin D.n × ℝ // p.2 ∈ Ico (0 : ℝ) 1 ∧ (D.toFun p.1 p.2).1 ∈ D.crossings}

namespace Pass

def comp (p : Pass D) : Fin D.n := p.1.1

def t (p : Pass D) : ℝ := p.1.2

noncomputable def pt (p : Pass D) : (ℝ × ℝ) × ℝ := D.toFun p.comp p.t

def cross (p : Pass D) : D.crossings := ⟨(D.toFun p.comp p.t).1, p.2.2⟩

@[ext] lemma ext {p q : Pass D} (h1 : p.comp = q.comp) (h2 : p.t = q.t) : p = q :=
  Subtype.ext (Prod.ext h1 h2)

lemma t_mem (p : Pass D) : p.t ∈ Ico (0 : ℝ) 1 := p.2.1

lemma toFun_fract (i : Fin D.n) (t : ℝ) : D.toFun i (Int.fract t) = D.toFun i t := by
  have := (D.periodic i).sub_int_mul_eq (x := t) ⌊t⌋
  rw [mul_one] at this
  exact this

noncomputable def mk' (i : Fin D.n) (t : ℝ) (h : (D.toFun i t).1 ∈ D.crossings) : Pass D :=
  ⟨(i, Int.fract t), ⟨Int.fract_nonneg t, Int.fract_lt_one t⟩, by rwa [toFun_fract]⟩

@[simp] lemma mk'_comp (i : Fin D.n) (t : ℝ) (h) : (mk' i t h : Pass D).comp = i := rfl
@[simp] lemma mk'_t (i : Fin D.n) (t : ℝ) (h) : (mk' i t h : Pass D).t = Int.fract t := rfl

@[simp] lemma pt_mk' (i : Fin D.n) (t : ℝ) (h) : (mk' i t h : Pass D).pt = D.toFun i t :=
  toFun_fract i t

lemma eq_of_pt_eq {p q : Pass D} (h : p.pt = q.pt) : p = q := by
  obtain ⟨h1, k, hk⟩ := D.eq _ _ _ _ h
  have hp := p.t_mem
  have hq := q.t_mem
  have hk0 : k = 0 := by
    have h1' : (k : ℝ) < 1 := by linarith [hp.1, hq.2]
    have h2' : (-1 : ℝ) < k := by linarith [hp.2, hq.1]
    have : k < 1 := by exact_mod_cast h1'
    have : -1 < k := by exact_mod_cast h2'
    omega
  ext
  · exact congrArg Fin.val h1
  · simpa [hk0] using hk.symm

end Pass

lemma Pass.cross_val (p : Pass D) : (p.cross : ℝ × ℝ) = p.pt.1 := rfl

lemma Pass.cross_eq_iff {p q : Pass D} : p.cross = q.cross ↔ p.pt.1 = q.pt.1 :=
  Subtype.ext_iff

lemma Pass.pt_ne_of_ne {p q : Pass D} (h : p ≠ q) : p.pt ≠ q.pt := fun h' => h (Pass.eq_of_pt_eq h')

lemma exists_pass_cross (x : D.crossings) : ∃ p : Pass D, p.cross = x := by
  obtain ⟨i, j, s, t, hs, ht, hne⟩ := x.2
  exact ⟨Pass.mk' i s (by rw [hs]; exact x.2), Subtype.ext (by simp [Pass.cross_val, hs])⟩

lemma exists_partner (p : Pass D) : ∃ q : Pass D, q.cross = p.cross ∧ q ≠ p := by
  obtain ⟨i, j, s, t, hs, ht, hne⟩ := p.cross.2
  have ha : (D.toFun i s).1 ∈ D.crossings := by rw [hs]; exact p.cross.2
  have hb : (D.toFun j t).1 ∈ D.crossings := by rw [ht]; exact p.cross.2
  by_cases h : (Pass.mk' i s ha).pt = p.pt
  · refine ⟨Pass.mk' j t hb, Subtype.ext (by simp [Pass.cross_val, ht]), fun h' => hne ?_⟩
    rw [← Pass.pt_mk' i s ha, ← Pass.pt_mk' j t hb, h, h']
  · exact ⟨Pass.mk' i s ha, Subtype.ext (by simp [Pass.cross_val, hs]),
      fun h' => h (by rw [h'])⟩

lemma partner_unique {p q q' : Pass D} (hq : q.cross = p.cross) (hq' : q'.cross = p.cross)
    (h : q ≠ p) (h' : q' ≠ p) : q = q' := by
  rw [Pass.cross_eq_iff] at hq hq'
  rcases D.no_triple _ _ _ _ _ _ hq.symm hq'.symm with e | e | e
  · exact absurd (Pass.eq_of_pt_eq e).symm h
  · exact absurd (Pass.eq_of_pt_eq e).symm h'
  · exact Pass.eq_of_pt_eq e

noncomputable def partnerFun (p : Pass D) : Pass D := (exists_partner p).choose

lemma partnerFun_cross (p : Pass D) : (partnerFun p).cross = p.cross :=
  (exists_partner p).choose_spec.1

lemma partnerFun_ne (p : Pass D) : partnerFun p ≠ p := (exists_partner p).choose_spec.2

lemma partnerFun_partnerFun (p : Pass D) : partnerFun (partnerFun p) = p := by
  by_contra h
  exact partnerFun_ne (partnerFun p) (partner_unique
    ((partnerFun_cross _).trans (partnerFun_cross p)) (partnerFun_cross p) h
    (partnerFun_ne p))

variable (D) in
noncomputable def partner : Pass D ≃ Pass D :=
  ⟨partnerFun, partnerFun, partnerFun_partnerFun, partnerFun_partnerFun⟩

noncomputable def Pass.over (p : Pass D) : Bool := decide ((partner D p).pt.2 < p.pt.2)

@[simp] lemma partner_partner (p : Pass D) : partner D (partner D p) = p :=
  partnerFun_partnerFun p

@[simp] lemma cross_partner (p : Pass D) : (partner D p).cross = p.cross := partnerFun_cross p

lemma partner_ne (p : Pass D) : partner D p ≠ p := partnerFun_ne p

lemma eq_partner_of_cross_eq {p q : Pass D} (h : q.cross = p.cross) (hne : q ≠ p) :
    q = partner D p :=
  partner_unique h (cross_partner p) hne (partner_ne p)

lemma height_ne_partner (p : Pass D) : (partner D p).pt.2 ≠ p.pt.2 := by
  intro h
  have h1 := Pass.cross_eq_iff.1 (cross_partner p)
  exact Pass.pt_ne_of_ne (partner_ne p) (Prod.ext h1 h)

lemma over_partner (p : Pass D) : (partner D p).over = !p.over := by
  have := height_ne_partner p
  unfold Pass.over
  rw [partner_partner]
  rcases lt_or_gt_of_ne this with h | h
  · simp [h, not_lt.2 h.le]
  · simp [h, not_lt.2 h.le]

lemma cross_over_injective : Function.Injective (fun p : Pass D => (p.cross, p.over)) := by
  intro p q h
  simp only [Prod.mk.injEq] at h
  by_contra hne
  have := eq_partner_of_cross_eq h.1.symm (Ne.symm hne)
  rw [this, over_partner] at h
  cases hp : p.over <;> simp [hp] at h

noncomputable instance : Fintype (Pass D) := by
  haveI : Finite D.crossings := D.finite.to_subtype
  haveI : Finite (Pass D) := Finite.of_injective _ cross_over_injective
  exact Fintype.ofFinite _

noncomputable instance : DecidableEq (Pass D) := Classical.decEq _

noncomputable def gap (p q : Pass D) : ℝ := if p.t < q.t then q.t - p.t else q.t - p.t + 1

lemma gap_pos (p q : Pass D) : 0 < gap p q := by
  obtain ⟨_, _⟩ := q.t_mem; obtain ⟨_, _⟩ := p.t_mem
  unfold gap; split_ifs <;> linarith

lemma gap_le_one (p q : Pass D) : gap p q ≤ 1 := by
  obtain ⟨_, _⟩ := q.t_mem; obtain ⟨_, _⟩ := p.t_mem
  unfold gap; split_ifs <;> linarith

lemma eq_of_sub_int {x y : ℝ} (hx : x ∈ Ioc (0 : ℝ) 1) (hy : y ∈ Ioc (0 : ℝ) 1) {k : ℤ}
    (h : x - y = k) : x = y := by
  have h1 : (k : ℝ) < 1 := by linarith [hx.2, hy.1]
  have h2 : (-1 : ℝ) < k := by linarith [hx.1, hy.2]
  have : k = 0 := by
    have : k < 1 := by exact_mod_cast h1
    have : -1 < k := by exact_mod_cast h2
    omega
  rw [this, Int.cast_zero] at h; linarith

lemma gap_sub_int (p q : Pass D) : ∃ k : ℤ, gap p q - (q.t - p.t) = k := by
  unfold gap; split_ifs
  · exact ⟨0, by simp⟩
  · exact ⟨1, by simp⟩

lemma eq_of_gap_eq {p q q' : Pass D} (hc : q.comp = q'.comp) (h : gap p q = gap p q') :
    q = q' := by
  obtain ⟨_, _⟩ := q.t_mem; obtain ⟨_, _⟩ := q'.t_mem
  refine Pass.ext hc ?_
  unfold gap at h; split_ifs at h <;> linarith

lemma gap_of_lifts {p r : Pass D} {s u : ℝ} (hs : Int.fract s = p.t) (hu : Int.fract u = r.t)
    (h0 : 0 < u - s) (h1 : u - s ≤ 1) : u - s = gap p r := by
  obtain ⟨k, hk⟩ := gap_sub_int p r
  refine eq_of_sub_int ⟨h0, h1⟩ ⟨gap_pos p r, gap_le_one p r⟩ (k := ⌊u⌋ - ⌊s⌋ - k) ?_
  have e1 := Int.floor_add_fract u
  have e2 := Int.floor_add_fract s
  push_cast
  rw [hu] at e1; rw [hs] at e2
  linarith

lemma exists_succ (p : Pass D) : ∃ q : Pass D, q.comp = p.comp ∧
    ∀ q' : Pass D, q'.comp = p.comp → gap p q ≤ gap p q' := by
  obtain ⟨q, hq, hmin⟩ := (Finset.univ.filter (fun q : Pass D => q.comp = p.comp)).exists_min_image
    (gap p) ⟨p, by simp⟩
  exact ⟨q, by simpa using hq, fun q' h' => hmin q' (by simpa using h')⟩

noncomputable def succFun (p : Pass D) : Pass D := (exists_succ p).choose

lemma succFun_comp (p : Pass D) : (succFun p).comp = p.comp := (exists_succ p).choose_spec.1

lemma succFun_min (p : Pass D) {r : Pass D} (h : r.comp = p.comp) :
    gap p (succFun p) ≤ gap p r :=
  (exists_succ p).choose_spec.2 r h

lemma succFun_injective : Function.Injective (succFun : Pass D → Pass D) := by
  intro p p' h
  by_contra hne
  have hc : p'.comp = p.comp := by rw [← succFun_comp p', ← h, succFun_comp]
  have h1 := succFun_min p hc
  have h2 := succFun_min p' hc.symm
  rw [h] at h1
  have ht : p.t ≠ p'.t := fun ht => hne (Pass.ext hc.symm ht)
  obtain ⟨_, _⟩ := p.t_mem; obtain ⟨_, _⟩ := p'.t_mem; obtain ⟨_, _⟩ := (succFun p').t_mem
  unfold gap at h1 h2
  rcases lt_or_gt_of_ne ht with h3 | h3 <;> split_ifs at h1 h2 <;> linarith

variable (D) in
noncomputable def succ : Pass D ≃ Pass D :=
  Equiv.ofBijective succFun (Finite.injective_iff_bijective.1 succFun_injective)

noncomputable def overPass (x : D.crossings) : Pass D :=
  let p : Pass D := (exists_pass_cross x).choose
  if p.over then p else partner D p

noncomputable def underPass (x : D.crossings) : Pass D := partner D (overPass x)

lemma overPass_over (x : D.crossings) : (overPass x).over = true := by
  unfold overPass
  dsimp only
  split_ifs with h
  · exact h
  · simpa [over_partner] using h

lemma underPass_over (x : D.crossings) : (underPass x).over = false := by
  simp [underPass, over_partner, overPass_over]

lemma cross_overPass (x : D.crossings) : (overPass x).cross = x := by
  unfold overPass
  dsimp only
  split_ifs <;> simp [(exists_pass_cross x).choose_spec]

lemma cross_underPass (x : D.crossings) : (underPass x).cross = x := by
  simp [underPass, cross_overPass]

lemma eq_overPass {p : Pass D} (h : p.over = true) : p = overPass p.cross :=
  cross_over_injective (by simp [cross_overPass, overPass_over, h])

lemma eq_underPass {p : Pass D} (h : p.over = false) : p = underPass p.cross :=
  cross_over_injective (by simp [cross_underPass, underPass_over, h])

noncomputable def ε (x : D.crossings) : ℤˣ :=
  if D.crossingSign (overPass x).comp (overPass x).t (underPass x).comp (underPass x).t = 1
  then 1 else -1

variable (D) in
noncomputable def freeCount : ℕ :=
  by classical exact (Finset.univ.filter (fun i : Fin D.n => ∀ p : Pass D, p.comp ≠ i)).card

noncomputable def leg (x : D.crossings) (k : ZMod 4) : Pass D × Bool :=
  if k = 0 then (underPass x, false) else if k = 1 then (overPass x, ε x = 1)
  else if k = 2 then (underPass x, true) else (overPass x, ε x ≠ 1)

lemma zmod4_cases (k : ZMod 4) : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by
  revert k; decide

@[simp] lemma leg_zero (x : D.crossings) : leg x 0 = (underPass x, false) := by simp [leg]
@[simp] lemma leg_one (x : D.crossings) : leg x 1 = (overPass x, decide (ε x = 1)) := by
  simp [leg, show (1 : ZMod 4) ≠ 0 by decide]
@[simp] lemma leg_two (x : D.crossings) : leg x 2 = (underPass x, true) := by
  simp [leg, show (2 : ZMod 4) ≠ 0 by decide, show (2 : ZMod 4) ≠ 1 by decide]
@[simp] lemma leg_three (x : D.crossings) : leg x 3 = (overPass x, decide (ε x ≠ 1)) := by
  simp [leg, show (3 : ZMod 4) ≠ 0 by decide, show (3 : ZMod 4) ≠ 1 by decide,
    show (3 : ZMod 4) ≠ 2 by decide]

noncomputable def legOf (g : Pass D × Bool) : D.crossings × ZMod 4 :=
  (g.1.cross, if g.1.over then (if g.2 = decide (ε g.1.cross = 1) then 1 else 3)
    else (if g.2 then 2 else 0))

variable (D) in
noncomputable def legEquiv : D.crossings × ZMod 4 ≃ Pass D × Bool where
  toFun d := leg d.1 d.2
  invFun := legOf
  left_inv d := by
    obtain ⟨x, k⟩ := d
    rcases zmod4_cases k with rfl | rfl | rfl | rfl <;>
      simp [legOf, cross_overPass, cross_underPass, overPass_over, underPass_over]
  right_inv g := by
    obtain ⟨p, e⟩ := g
    cases h : p.over
    · cases e <;> simp [legOf, h, ← eq_underPass h]
    · by_cases he : e = decide (ε p.cross = 1)
      · simp [legOf, h, he, ← eq_overPass h]
      · simp only [legOf, h, he]
        revert he
        cases e <;> by_cases hε : ε p.cross = 1 <;> simp [hε, (eq_overPass h).symm]

noncomputable def germα (g : Pass D × Bool) : Pass D × Bool :=
  if g.2 then (succ D g.1, false) else ((succ D).symm g.1, true)

lemma germα_germα (g : Pass D × Bool) : germα (germα g) = g := by
  obtain ⟨p, _ | _⟩ := g <;> simp [germα]

lemma germα_ne (g : Pass D × Bool) : germα g ≠ g := by
  obtain ⟨p, _ | _⟩ := g <;> simp [germα]

variable (D) in
noncomputable def code : Code.LinkCode where
  C := D.crossings
  fin := D.finite.fintype
  dec := Classical.decEq _
  α d := (legEquiv D).symm (germα (legEquiv D d))
  α_α d := by simp [germα_germα]
  α_ne d h := germα_ne (legEquiv D d) (by simpa using congrArg (legEquiv D) h)
  free := freeCount D

variable (D) in
noncomputable def orient : (code D).Orientation where
  out d := (legEquiv D d).2
  opp c i := by
    have (x : D.crossings) (i : ZMod 4) : (leg x (i + 2)).2 = !(leg x i).2 := by
      have h1 : (1 : ZMod 4) + 2 = 3 := by decide
      have h2 : (2 : ZMod 4) + 2 = 0 := by decide
      have h3 : (3 : ZMod 4) + 2 = 1 := by decide
      rcases zmod4_cases i with rfl | rfl | rfl | rfl <;> simp [h1, h2, h3]
    exact this c i
  edge d := by
    change ((legEquiv D) ((legEquiv D).symm (germα (legEquiv D d)))).2 = _
    rw [Equiv.apply_symm_apply]
    obtain ⟨p, _ | _⟩ := legEquiv D d <;> simp [germα]


lemma succ_apply (p : Pass D) : succ D p = succFun p := rfl

lemma eq_succ_iff_min {p q : Pass D} :
    q = succ D p ↔ q.comp = p.comp ∧ ∀ r : Pass D, r.comp = p.comp → gap p q ≤ gap p r := by
  refine ⟨fun h => h ▸ ⟨succFun_comp p, fun r => succFun_min p⟩, fun ⟨hc, hmin⟩ => ?_⟩
  exact eq_of_gap_eq (by rw [hc, succ_apply, succFun_comp]) (le_antisymm
    (hmin _ (succFun_comp p)) (succFun_min p hc))

lemma fract_add_gap {p r : Pass D} {s : ℝ} (hs : Int.fract s = p.t) :
    Int.fract (s + gap p r) = r.t := by
  obtain ⟨k, hk⟩ := gap_sub_int p r
  obtain ⟨h0, h1⟩ := r.t_mem
  refine Int.fract_eq_iff.2 ⟨h0, h1, ⌊s⌋ + k, ?_⟩
  have := Int.floor_add_fract s
  rw [hs] at this
  push_cast
  linarith

lemma fract_t (p : Pass D) : Int.fract p.t = p.t := Int.fract_eq_self.2 p.t_mem

theorem eq_succ_iff {p q : Pass D} :
    q = succ D p ↔ q.comp = p.comp ∧ ∃ s u : ℝ, Int.fract s = p.t ∧ Int.fract u = q.t ∧
      s < u ∧ u ≤ s + 1 ∧ ∀ r : Pass D, r.comp = p.comp → ∀ v : ℝ, Int.fract v = r.t →
        ¬ (s < v ∧ v < u) := by
  rw [eq_succ_iff_min]
  constructor
  · rintro ⟨hc, hmin⟩
    refine ⟨hc, p.t, p.t + gap p q, fract_t p, fract_add_gap (fract_t p), by
      linarith [gap_pos p q], by linarith [gap_le_one p q], fun r hr v hv ⟨h1, h2⟩ => ?_⟩
    have := gap_of_lifts (fract_t p) hv (by linarith) (by linarith [gap_le_one p q])
    linarith [hmin r hr]
  · rintro ⟨hc, s, u, hs, hu, h1, h2, hbet⟩
    refine ⟨hc, fun r hr => ?_⟩
    have hg := gap_of_lifts hs hu (by linarith) (by linarith)
    by_contra hlt
    exact hbet r hr (s + gap p r) (fract_add_gap hs) ⟨by linarith [gap_pos p r], by linarith⟩

theorem succ_eq_self_iff {p : Pass D} : succ D p = p ↔ ∀ r : Pass D, r.comp = p.comp → r = p := by
  constructor
  · intro h r hr
    have h1 := (eq_succ_iff_min.1 h.symm).2 r hr
    have h2 : gap p p = 1 := by simp [gap]
    exact eq_of_gap_eq (p := p) hr (by rw [h2]; exact le_antisymm (gap_le_one p r) (h2 ▸ h1))
  · intro h
    exact (eq_succ_iff_min.2 ⟨rfl, fun r hr => (h r hr).symm ▸ le_rfl⟩).symm

lemma succ_comp (p : Pass D) : (succ D p).comp = p.comp := succFun_comp p


lemma velocity_periodic (i : Fin D.n) : Function.Periodic (D.velocity i) 1 := by
  intro t
  unfold velocity
  rw [← deriv_comp_add_const]
  congr 1
  funext s
  rw [D.periodic i s]

lemma velocity_fract (i : Fin D.n) (t : ℝ) : D.velocity i (Int.fract t) = D.velocity i t := by
  have := (velocity_periodic i).sub_int_mul_eq (x := t) ⌊t⌋
  rw [mul_one] at this
  exact this

lemma crossingSign_fract (i : Fin D.n) (s : ℝ) (j : Fin D.n) (t : ℝ) :
    D.crossingSign i (Int.fract s) j (Int.fract t) = D.crossingSign i s j t := by
  simp [crossingSign, velocity_fract]

lemma crossingSign_swap (i : Fin D.n) (s : ℝ) (j : Fin D.n) (t : ℝ) :
    D.crossingSign j t i s = - D.crossingSign i s j t := by
  unfold crossingSign
  rw [← Left.sign_neg]
  congr 1
  ring

lemma crossingSign_ne_zero {i j : Fin D.n} {s t : ℝ} (h : (D.toFun i s).1 = (D.toFun j t).1)
    (hne : D.toFun i s ≠ D.toFun j t) : D.crossingSign i s j t ≠ 0 :=
  sign_ne_zero.2 (D.transverse i j s t h hne)

lemma crossingSign_partner_ne_zero (p : Pass D) :
    D.crossingSign p.comp p.t (partner D p).comp (partner D p).t ≠ 0 :=
  crossingSign_ne_zero (Pass.cross_eq_iff.1 (cross_partner p)).symm
    (Pass.pt_ne_of_ne (partner_ne p).symm)

noncomputable def sgn (x : D.crossings) : SignType :=
  D.crossingSign (overPass x).comp (overPass x).t (underPass x).comp (underPass x).t

lemma sgn_ne_zero (x : D.crossings) : sgn x ≠ 0 := crossingSign_partner_ne_zero (overPass x)

lemma ε_coe (x : D.crossings) : ((ε x : ℤˣ) : ℤ) = ((sgn x : SignType) : ℤ) := by
  have := sgn_ne_zero x
  unfold ε
  change ((if sgn x = 1 then 1 else -1 : ℤˣ) : ℤ) = _
  rcases (sgn x).trichotomy with h | h | h <;> simp_all

theorem sign_code (x : D.crossings) : (code D).sign (orient D) x = ε x := by
  unfold Code.LinkCode.sign
  change (if (leg x (if (leg x 0).2 then 3 else 1)).2 then 1 else -1) = ε x
  rcases Int.units_eq_one_or (ε x) with h | h <;> simp [h]

lemma isCrossing_iff {x : D.crossings} {i : Fin D.n} {s : ℝ} {j : Fin D.n} {t : ℝ} :
    D.IsCrossing x i s j t ↔ ∃ (h1 : (D.toFun i s).1 ∈ D.crossings)
      (h2 : (D.toFun j t).1 ∈ D.crossings), Pass.mk' i s h1 = overPass x ∧
        Pass.mk' j t h2 = underPass x := by
  constructor
  · rintro ⟨h1, h2, h3⟩
    have m1 : (D.toFun i s).1 ∈ D.crossings := h1 ▸ x.2
    have m2 : (D.toFun j t).1 ∈ D.crossings := h2 ▸ x.2
    have c1 : (Pass.mk' i s m1).cross = x := Subtype.ext (by simp [Pass.cross_val, h1])
    have c2 : (Pass.mk' j t m2).cross = x := Subtype.ext (by simp [Pass.cross_val, h2])
    have hne : Pass.mk' j t m2 ≠ Pass.mk' i s m1 := fun h => by
      have := congrArg Pass.pt h
      simp only [Pass.pt_mk'] at this
      rw [this] at h3
      exact lt_irrefl _ h3
    have hp := eq_partner_of_cross_eq (c2.trans c1.symm) hne
    have ho : (Pass.mk' i s m1).over = true := by
      simp only [Pass.over, decide_eq_true_eq, ← hp, Pass.pt_mk']
      exact h3
    refine ⟨m1, m2, ?_, ?_⟩
    · rw [eq_overPass ho, c1]
    · rw [hp, eq_overPass ho, c1]; rfl
  · rintro ⟨m1, m2, h1, h2⟩
    have e1 := congrArg Pass.pt h1
    have e2 := congrArg Pass.pt h2
    simp only [Pass.pt_mk'] at e1 e2
    have ho := overPass_over x
    simp only [Pass.over, decide_eq_true_eq] at ho
    refine ⟨?_, ?_, ?_⟩
    · rw [e1]; exact congrArg Subtype.val (cross_overPass x)
    · rw [e2]; exact congrArg Subtype.val (cross_underPass x)
    · rw [e1, e2]; exact ho

lemma isCrossing_overPass (x : D.crossings) :
    D.IsCrossing x (overPass x).comp (overPass x).t (underPass x).comp (underPass x).t := by
  have h1 := congrArg Subtype.val (cross_overPass x)
  have h2 := congrArg Subtype.val (cross_underPass x)
  have ho := overPass_over x
  simp only [Pass.over, decide_eq_true_eq] at ho
  exact ⟨h1, h2, ho⟩

theorem hasSign_iff_sgn (x : D.crossings) (e : SignType) : D.HasSign x e ↔ sgn x = e := by
  constructor
  · rintro ⟨i, s, j, t, hc, he⟩
    obtain ⟨m1, m2, h1, h2⟩ := isCrossing_iff.1 hc
    rw [← he, sgn, ← h1, ← h2]
    exact crossingSign_fract i s j t
  · rintro rfl
    exact ⟨_, _, _, _, isCrossing_overPass x, rfl⟩

theorem hasSign_iff_sign (x : D.crossings) (e : SignType) :
    D.HasSign x e ↔ (((code D).sign (orient D) x : ℤˣ) : ℤ) = (e : ℤ) := by
  rw [hasSign_iff_sgn, sign_code, ε_coe]
  constructor
  · rintro rfl; rfl
  · intro h
    have := sgn_ne_zero x
    rcases (sgn x).trichotomy with h' | h' | h' <;> rcases e.trichotomy with h'' | h'' | h'' <;>
      simp_all


lemma pass_comp_crossings (p : Pass D) : (D.toFun p.comp p.t).1 ∈ D.crossings := p.2.2

theorem code_trivial (h : D.IsTrivialKnot) : IsEmpty (code D).C ∧ (code D).free = 1 := by
  have hC : IsEmpty D.crossings := by rw [h.2]; infer_instance
  have hP : IsEmpty (Pass D) := ⟨fun p => hC.false p.cross⟩
  refine ⟨hC, ?_⟩
  change freeCount D = 1
  unfold freeCount
  rw [Finset.filter_true_of_mem (fun i _ p => (hP.false p).elim), Finset.card_univ,
    Fintype.card_fin,
    h.1]

theorem code_empty (h : D.n = 0) : IsEmpty (code D).C ∧ (code D).free = 0 := by
  have hn : IsEmpty (Fin D.n) := by rw [h]; infer_instance
  refine ⟨⟨fun x => ?_⟩, ?_⟩
  · obtain ⟨i, _, _, _, _⟩ := x.2
    exact hn.false i
  · change freeCount D = 0
    unfold freeCount
    simp


section Transfer

variable {D' : PlaneDiagram} (f : Pass D ≃ Pass D') (hover : ∀ p, (f p).over = p.over)

include hover in
lemma transfer_overPass (x : D.crossings) : overPass (f (overPass x)).cross = f (overPass x) :=
  (eq_overPass (by rw [hover, overPass_over])).symm

include hover in
lemma over_symm (p : Pass D') : (f.symm p).over = p.over := by
  rw [← hover, Equiv.apply_symm_apply]

noncomputable def transferCross : D.crossings ≃ D'.crossings where
  toFun x := (f (overPass x)).cross
  invFun x := (f.symm (overPass x)).cross
  left_inv x := by
    dsimp only
    rw [transfer_overPass f hover, Equiv.symm_apply_apply, cross_overPass]
  right_inv x := by
    dsimp only
    have h : (f.symm (overPass x)).over = true := by rw [over_symm f hover, overPass_over]
    rw [← eq_overPass h, Equiv.apply_symm_apply, cross_overPass]

lemma transferCross_apply (x : D.crossings) :
    transferCross f hover x = (f (overPass x)).cross := rfl

lemma overPass_transferCross (x : D.crossings) :
    overPass (transferCross f hover x) = f (overPass x) := transfer_overPass f hover x

variable (hpart : ∀ p, f (partner D p) = partner D' (f p))
  (hε : ∀ p, ε (f p).cross = ε p.cross)

include hpart in
lemma underPass_transferCross (x : D.crossings) :
    underPass (transferCross f hover x) = f (underPass x) := by
  rw [underPass, overPass_transferCross, underPass, hpart]

include hε in
lemma ε_transferCross (x : D.crossings) : ε (transferCross f hover x) = ε x := by
  rw [transferCross_apply, hε, cross_overPass]

include hpart hε in
lemma leg_transferCross (x : D.crossings) (k : ZMod 4) :
    leg (transferCross f hover x) k = Prod.map f id (leg x k) := by
  rcases zmod4_cases k with rfl | rfl | rfl | rfl <;>
    simp [overPass_transferCross, underPass_transferCross f hover hpart,
      ε_transferCross f hover hε]

variable (hsucc : ∀ p, f (succ D p) = succ D' (f p))

include hsucc in
lemma germα_map (g : Pass D × Bool) : germα (Prod.map f id g) = Prod.map f id (germα g) := by
  obtain ⟨p, _ | _⟩ := g
  · have : f ((succ D).symm p) = (succ D').symm (f p) := by
      rw [Equiv.eq_symm_apply, ← hsucc, Equiv.apply_symm_apply]
    simp [germα, this]
  · simp [germα, hsucc]

include hpart hε hsucc in
lemma α_transferCross (c : D.crossings) (k : ZMod 4) :
    (code D').α (transferCross f hover c, k) =
      (transferCross f hover ((code D).α (c, k)).1, ((code D).α (c, k)).2) := by
  have hleg : ∀ x : D.crossings × ZMod 4,
      legEquiv D' (transferCross f hover x.1, x.2) = Prod.map f id (legEquiv D x) :=
    fun x => leg_transferCross f hover hpart hε x.1 x.2
  change (legEquiv D').symm (germα (legEquiv D' (transferCross f hover c, k))) = _
  rw [Equiv.symm_apply_eq, hleg (c, k), germα_map f hsucc]
  change _ = legEquiv D' (transferCross f hover ((legEquiv D).symm _).1, ((legEquiv D).symm _).2)
  rw [hleg, Equiv.apply_symm_apply]
  rfl

include hover hpart hε hsucc in
theorem nonempty_oIso_of_pass_equiv (hfree : freeCount D = freeCount D') :
    Nonempty (Code.LinkCode.OIso (orient D) (orient D')) :=
  ⟨{ e := transferCross f hover
     r := fun _ => 0
     r_even := fun _ => Or.inl rfl
     comm := fun c i => by
       simp only [add_zero]
       exact α_transferCross f hover hpart hε hsucc c i
     free_eq := hfree
     out_eq := fun c i => by
       rw [add_zero]
       exact congrArg Prod.snd
         (leg_transferCross f hover hpart hε (show D.crossings from c) i) }⟩

end Transfer


section Image

variable {D' : PlaneDiagram} (H : ((ℝ × ℝ) × ℝ) ≃ ((ℝ × ℝ) × ℝ))
  (hfib : ∀ y y', (H y).1 = (H y').1 ↔ y.1 = y'.1) (σ : Fin D.n ≃ Fin D'.n)
  (φ : Fin D.n → ℝ ≃ ℝ) (hL : ∀ i s, H (D.toFun i s) = D'.toFun (σ i) (φ i s))

include hfib in
lemma hfib_symm (y y' : (ℝ × ℝ) × ℝ) : (H.symm y).1 = (H.symm y').1 ↔ y.1 = y'.1 := by
  rw [← hfib, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

lemma mem_crossings_of_map {D₂ : PlaneDiagram} (G : ((ℝ × ℝ) × ℝ) ≃ ((ℝ × ℝ) × ℝ))
    (hG : ∀ y y', (G y).1 = (G y').1 ↔ y.1 = y'.1) {y z : (ℝ × ℝ) × ℝ} (hy : y.1 = z.1)
    (hne : y ≠ z) {i : Fin D₂.n} {s : ℝ} {j : Fin D₂.n} {t : ℝ} (hi : G y = D₂.toFun i s)
    (hj : G z = D₂.toFun j t) : (D₂.toFun i s).1 ∈ D₂.crossings :=
  ⟨i, j, s, t, rfl, by rw [← hi, ← hj]; exact ((hG y z).2 hy).symm,
    by rw [← hi, ← hj]; exact G.injective.ne hne⟩

include hL in
lemma hL_symm (j : Fin D'.n) (t : ℝ) :
    H.symm (D'.toFun j t) = D.toFun (σ.symm j) ((φ (σ.symm j)).symm t) := by
  rw [Equiv.symm_apply_eq, hL]
  simp

include hfib hL in
lemma image_mem (p : Pass D) : (D'.toFun (σ p.comp) (φ p.comp p.t)).1 ∈ D'.crossings :=
  mem_crossings_of_map H hfib (Pass.cross_eq_iff.1 (cross_partner p)).symm
    (Pass.pt_ne_of_ne (partner_ne p).symm) (hL _ _) (hL _ _)

include hfib hL in
lemma preimage_mem (p : Pass D') :
    (D.toFun (σ.symm p.comp) ((φ (σ.symm p.comp)).symm p.t)).1 ∈ D.crossings :=
  mem_crossings_of_map H.symm (hfib_symm H hfib)
    (Pass.cross_eq_iff.1 (cross_partner p)).symm (Pass.pt_ne_of_ne (partner_ne p).symm)
    (hL_symm H σ φ hL _ _) (hL_symm H σ φ hL _ _)

noncomputable def imageFwd (p : Pass D) : Pass D' :=
  Pass.mk' (σ p.comp) (φ p.comp p.t) (image_mem H hfib σ φ hL p)

noncomputable def imageBwd (p : Pass D') : Pass D :=
  Pass.mk' (σ.symm p.comp) ((φ (σ.symm p.comp)).symm p.t) (preimage_mem H hfib σ φ hL p)

lemma pt_imageFwd (p : Pass D) : (imageFwd H hfib σ φ hL p).pt = H p.pt := by
  rw [imageFwd, Pass.pt_mk', ← hL]; rfl

lemma pt_imageBwd (p : Pass D') : (imageBwd H hfib σ φ hL p).pt = H.symm p.pt := by
  rw [imageBwd, Pass.pt_mk', ← hL_symm H σ φ hL]; rfl

noncomputable def imageEquiv : Pass D ≃ Pass D' where
  toFun := imageFwd H hfib σ φ hL
  invFun := imageBwd H hfib σ φ hL
  left_inv p := Pass.eq_of_pt_eq (by rw [pt_imageBwd, pt_imageFwd, Equiv.symm_apply_apply])
  right_inv p := Pass.eq_of_pt_eq (by rw [pt_imageFwd, pt_imageBwd, Equiv.apply_symm_apply])

lemma pt_imageEquiv (p : Pass D) : (imageEquiv H hfib σ φ hL p).pt = H p.pt :=
  pt_imageFwd H hfib σ φ hL p

lemma imageEquiv_comp (p : Pass D) : (imageEquiv H hfib σ φ hL p).comp = σ p.comp := rfl

lemma imageEquiv_t (p : Pass D) :
    (imageEquiv H hfib σ φ hL p).t = Int.fract (φ p.comp p.t) := rfl

lemma imageEquiv_partner (p : Pass D) :
    imageEquiv H hfib σ φ hL (partner D p) = partner D' (imageEquiv H hfib σ φ hL p) := by
  apply eq_partner_of_cross_eq
  · rw [Pass.cross_eq_iff, pt_imageEquiv, pt_imageEquiv, hfib]
    exact Pass.cross_eq_iff.1 (cross_partner p)
  · exact fun h => partner_ne p ((imageEquiv H hfib σ φ hL).injective h)

lemma imageEquiv_over
    (hup : ∀ y y' : (ℝ × ℝ) × ℝ, y.1 = y'.1 → y.2 < y'.2 → (H y).2 < (H y').2) (p : Pass D) :
    (imageEquiv H hfib σ φ hL p).over = p.over := by
  have hx := Pass.cross_eq_iff.1 (cross_partner p)
  unfold Pass.over
  rw [← imageEquiv_partner, pt_imageEquiv, pt_imageEquiv]
  rcases lt_or_gt_of_ne (height_ne_partner p) with h | h
  · simp [h, hup _ _ hx h]
  · simp [not_lt.2 h.le, not_lt.2 (hup _ _ hx.symm h).le]

lemma freeCount_eq_of_equiv (f : Pass D ≃ Pass D') (hf : ∀ p, (f p).comp = σ p.comp) :
    freeCount D = freeCount D' := by
  unfold freeCount
  refine Finset.card_bij (fun i _ => σ i) (fun i hi => ?_) (fun _ _ _ _ h => σ.injective h)
    (fun j hj => ⟨σ.symm j, ?_, by simp⟩)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    intro p hp
    apply hi (f.symm p)
    apply σ.injective
    rw [← hf, Equiv.apply_symm_apply, hp]
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    intro p hp
    apply hj (f p)
    exact (hf p).trans (σ.eq_symm_apply.1 hp)

variable (hmono : ∀ i, StrictMono (φ i)) (hper : ∀ i s, φ i (s + 1) = φ i s + 1)

include hper in
lemma phi_add_int (i : Fin D.n) (s : ℝ) (k : ℤ) : φ i (s + k) = φ i s + k := by
  induction k using Int.induction_on with
  | zero => simp
  | succ k ih => push_cast at ih ⊢; rw [← add_assoc, hper, ih]; ring
  | pred k ih =>
    have := hper i (s + (-(k : ℝ) - 1))
    push_cast at ih ⊢
    have harg : s + (-(k : ℝ) - 1) + 1 = s + -(k : ℝ) := by ring
    rw [harg] at this
    linarith

include hmono hper in
lemma fract_phi_iff (i : Fin D.n) (x y : ℝ) :
    Int.fract (φ i x) = Int.fract (φ i y) ↔ Int.fract x = Int.fract y := by
  rw [Int.fract_eq_fract, Int.fract_eq_fract]
  constructor
  · rintro ⟨z, hz⟩
    refine ⟨z, ?_⟩
    have : φ i x = φ i (y + z) := by rw [phi_add_int φ hper]; linarith
    have := (hmono i).injective this
    linarith
  · rintro ⟨z, hz⟩
    refine ⟨z, ?_⟩
    rw [show x = y + z by linarith, phi_add_int φ hper]
    ring

include hmono hper in
lemma imageEquiv_succ (p : Pass D) :
    imageEquiv H hfib σ φ hL (succ D p) = succ D' (imageEquiv H hfib σ φ hL p) := by
  set f := imageEquiv H hfib σ φ hL
  obtain ⟨hc, s, u, hs, hu, h1, h2, hbet⟩ := eq_succ_iff.1 (rfl : succ D p = succ D p)
  set q := succ D p
  have hfr (r : Pass D) (v : ℝ) (hv : Int.fract v = r.t) :
      Int.fract (φ r.comp v) = (f r).t := by
    rw [imageEquiv_t, fract_phi_iff φ hmono hper, hv, fract_t]
  refine eq_succ_iff.2 ⟨by simp only [f, imageEquiv_comp, hc], φ p.comp s, φ p.comp u,
    hfr p s hs, by rw [← hc]; exact hfr q u hu, hmono _ h1, ?_, ?_⟩
  · rw [← hper]; exact (hmono _).monotone h2
  · intro r' hr' v' hv' ⟨hv1, hv2⟩
    set r := f.symm r'
    have himg : f r = r' := f.apply_symm_apply r'
    have hrc : r.comp = p.comp := by
      apply σ.injective
      rw [← imageEquiv_comp H hfib σ φ hL, himg, hr', imageEquiv_comp]
    set v := (φ p.comp).symm v'
    have hv : φ p.comp v = v' := Equiv.apply_symm_apply _ _
    refine hbet r hrc v ?_ ⟨?_, ?_⟩
    · rw [← fract_t r, ← fract_phi_iff φ hmono hper p.comp, hv, hv', ← himg, imageEquiv_t,
        hrc]

    · rw [← (hmono p.comp).lt_iff_lt, hv]; exact hv1
    · rw [← (hmono p.comp).lt_iff_lt, hv]; exact hv2

variable (hup : ∀ y y' : (ℝ × ℝ) × ℝ, y.1 = y'.1 → y.2 < y'.2 → (H y).2 < (H y').2)
  (hsign : ∀ p : Pass D, D'.crossingSign (σ p.comp) (φ p.comp p.t) (σ (partner D p).comp)
    (φ (partner D p).comp (partner D p).t) =
      D.crossingSign p.comp p.t (partner D p).comp (partner D p).t)

include hup hsign in
lemma imageEquiv_ε (p : Pass D) : ε (imageEquiv H hfib σ φ hL p).cross = ε p.cross := by
  set f := imageEquiv H hfib σ φ hL
  have hov := imageEquiv_over H hfib σ φ hL hup
  set o := overPass p.cross
  have hc : (f p).cross = (f o).cross := by
    cases h : p.over
    · rw [eq_underPass h, underPass, imageEquiv_partner, cross_partner]
    · exact congrArg (fun q => (f q).cross) (eq_overPass h)
  have h1 : overPass (f o).cross = f o := transfer_overPass f hov p.cross
  have h2 : underPass (f o).cross = f (partner D o) := by
    rw [underPass, h1, imageEquiv_partner]
  have hs : sgn (f o).cross = sgn p.cross := by
    rw [sgn, h1, h2, imageEquiv_comp, imageEquiv_comp, imageEquiv_t, imageEquiv_t,
      crossingSign_fract, hsign]
    rfl
  rw [hc]
  change (if sgn (f o).cross = 1 then 1 else -1 : ℤˣ) = (if sgn p.cross = 1 then 1 else -1)
  rw [hs]

include hfib hL hmono hper hup hsign in

theorem nonempty_oIso_of_map : Nonempty (Code.LinkCode.OIso (orient D) (orient D')) :=
  nonempty_oIso_of_pass_equiv (imageEquiv H hfib σ φ hL)
    (imageEquiv_over H hfib σ φ hL hup) (imageEquiv_partner H hfib σ φ hL)
    (imageEquiv_ε H hfib σ φ hL hup hsign) (imageEquiv_succ H hfib σ φ hL hmono hper)
    (freeCount_eq_of_equiv σ _ (imageEquiv_comp H hfib σ φ hL))

end Image

theorem Isotopic.exists_map {D' : PlaneDiagram} (h : D.Isotopic D') :
    ∃ (H : ((ℝ × ℝ) × ℝ) ≃ₜ ((ℝ × ℝ) × ℝ)) (σ : Fin D.n ≃ Fin D'.n)
      (φ : Fin D.n → ℝ ≃ₜ ℝ), (∀ y y', (H y).1 = (H y').1 ↔ y.1 = y'.1) ∧
      (∀ y y' : (ℝ × ℝ) × ℝ, y.1 = y'.1 → y.2 < y'.2 → (H y).2 < (H y').2) ∧
      (∀ i, StrictMono (φ i)) ∧ (∀ i s, φ i (s + 1) = φ i s + 1) ∧
      ∀ i s, H (D.toFun i s) = D'.toFun (σ i) (φ i s) := by
  obtain ⟨h, -, -, hfib, σ, hφ⟩ := h
  choose φ hmono hper hL using hφ
  exact ⟨h 1, σ, φ, fun y y' => (hfib 1 y y').1, fun y y' => (hfib 1 y y').2, hmono, hper, hL⟩


open Filter Topology in
lemma sign_det_chords {a b : ℝ → ℝ × ℝ} {a' b' : ℝ × ℝ} {s t : ℝ} (ha : HasDerivAt a a' s)
    (hb : HasDerivAt b b' t) {e₁ e₂ : ℝ} (h₁ : e₁ ≠ 0) (h₂ : e₂ ≠ 0)
    (hdet : a'.1 * b'.2 - a'.2 * b'.1 ≠ 0) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), SignType.sign ((a (s + e₁ * δ) - a s).1 * (b (t + e₂ * δ) - b t).2 -
      (a (s + e₁ * δ) - a s).2 * (b (t + e₂ * δ) - b t).1) =
        SignType.sign (e₁ * e₂ * (a'.1 * b'.2 - a'.2 * b'.1)) := by
  have he (e : ℝ) (h : e ≠ 0) : Tendsto (fun δ => e * δ) (𝓝[>] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have : Tendsto (fun δ => e * δ) (𝓝 0) (𝓝 (e * 0)) := (continuous_const_mul e).tendsto 0
      rw [mul_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with δ hδ
      exact mul_ne_zero h (ne_of_gt hδ)
  have tA := (hasDerivAt_iff_tendsto_slope_zero.1 ha).comp (he e₁ h₁)
  have tB := (hasDerivAt_iff_tendsto_slope_zero.1 hb).comp (he e₂ h₂)
  have a1 := (continuous_fst.tendsto a').comp tA
  have a2 := (continuous_snd.tendsto a').comp tA
  have b1 := (continuous_fst.tendsto b').comp tB
  have b2 := (continuous_snd.tendsto b').comp tB
  have hc := (a1.mul b2).sub (a2.mul b1)
  have hev : ∀ᶠ δ in 𝓝[>] (0 : ℝ), SignType.sign
      (((fun x => ((e₁ * x)⁻¹ • (a (s + e₁ * x) - a s)).1 * ((e₂ * x)⁻¹ •
        (b (t + e₂ * x) - b t)).2 - ((e₁ * x)⁻¹ • (a (s + e₁ * x) - a s)).2 *
          ((e₂ * x)⁻¹ • (b (t + e₂ * x) - b t)).1)) δ) =
        SignType.sign (a'.1 * b'.2 - a'.2 * b'.1) := by
    rcases lt_or_gt_of_ne hdet with h | h
    · filter_upwards [hc.eventually (gt_mem_nhds h)] with δ hδ
      rw [sign_neg h, sign_neg]
      simpa using hδ
    · filter_upwards [hc.eventually (lt_mem_nhds h)] with δ hδ
      rw [sign_pos h, sign_pos]
      simpa using hδ
  filter_upwards [hev, self_mem_nhdsWithin] with δ hδ hpos
  have hδ0 : δ ≠ 0 := ne_of_gt hpos
  have key : (a (s + e₁ * δ) - a s).1 * (b (t + e₂ * δ) - b t).2 -
      (a (s + e₁ * δ) - a s).2 * (b (t + e₂ * δ) - b t).1 =
      (e₁ * e₂ * δ ^ 2) * (((e₁ * δ)⁻¹ • (a (s + e₁ * δ) - a s)).1 * ((e₂ * δ)⁻¹ •
        (b (t + e₂ * δ) - b t)).2 - ((e₁ * δ)⁻¹ • (a (s + e₁ * δ) - a s)).2 *
          ((e₂ * δ)⁻¹ • (b (t + e₂ * δ) - b t)).1) := by
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    field_simp
  rw [key, sign_mul, hδ, mul_comm (e₁ * e₂), sign_mul, sign_mul, sign_mul,
    sign_pos (by positivity : (0 : ℝ) < δ ^ 2), sign_mul e₁ e₂, one_mul]

lemma hasDerivAt_proj (i : Fin D.n) (s : ℝ) :
    HasDerivAt (fun t => (D.toFun i t).1) (D.velocity i s) s :=
  (((D.smooth i).fst).differentiable (by simp)).differentiableAt.hasDerivAt

open Filter Topology in
theorem sgn_chords (x : D.crossings) {e₁ e₂ : ℝ} (h₁ : e₁ ≠ 0) (h₂ : e₂ ≠ 0) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      SignType.sign
        (((D.toFun (overPass x).comp ((overPass x).t + e₁ * δ)).1 - x).1 *
          ((D.toFun (underPass x).comp ((underPass x).t + e₂ * δ)).1 - x).2 -
        ((D.toFun (overPass x).comp ((overPass x).t + e₁ * δ)).1 - x).2 *
          ((D.toFun (underPass x).comp ((underPass x).t + e₂ * δ)).1 - x).1) =
        SignType.sign (e₁ * e₂) * sgn x := by
  have hx1 : (D.toFun (overPass x).comp (overPass x).t).1 = x :=
    congrArg Subtype.val (cross_overPass x)
  have hx2 : (D.toFun (underPass x).comp (underPass x).t).1 = x :=
    congrArg Subtype.val (cross_underPass x)
  have hdet := D.transverse _ _ _ _ (hx1.trans hx2.symm)
    (Pass.pt_ne_of_ne (partner_ne (overPass x)).symm)
  have := sign_det_chords (hasDerivAt_proj (D := D) (overPass x).comp (overPass x).t)
    (hasDerivAt_proj (D := D) (underPass x).comp (underPass x).t) h₁ h₂ hdet
  rw [hx1, hx2, sign_mul] at this
  exact this


theorem free_or_pass (h : D.n ≠ 0) : (code D).free ≠ 0 ∨ Nonempty (Pass D) := by
  by_cases hP : Nonempty (Pass D)
  · exact Or.inr hP
  · left
    change freeCount D ≠ 0
    unfold freeCount
    rw [not_nonempty_iff] at hP
    have : (⟨0, Nat.pos_of_ne_zero h⟩ : Fin D.n) ∈
        Finset.univ.filter (fun i : Fin D.n => ∀ p : Pass D, p.comp ≠ i) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact fun p => (hP.false p).elim

    exact Finset.card_ne_zero.2 ⟨_, this⟩

end Khovanov.PlaneDiagram
