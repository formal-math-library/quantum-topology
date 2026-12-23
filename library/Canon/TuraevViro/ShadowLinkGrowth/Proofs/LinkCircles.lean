/-
The curves of a fundamental shadow link.
-/
import Canon.Lemmas.Topology.FundamentalShadowLink.Shadow.Thickening
import Canon.TuraevViro.ShadowLinkGrowth.Proofs.ExteriorTori

/-!
# The components of a fundamental shadow link

The middle third of an edge of a tetrahedron, run through in the direction of a strand, ends where
the following strand starts, so the strands of one orbit make a closed curve.  Two orbits that
meet are the same, up to the direction.

## Main results

* `FundamentalShadowLink.strandCycle_eq_of_mem`: curves that meet are equal.
-/

noncomputable section

open Set Topology Equiv
open scoped unitInterval

namespace FundamentalShadowLink

variable {g : ℕ} (D : FundamentalShadowLink g)

/-- A point of the middle third of the edge between the corners `0` and `1`. -/
def edgeBase (s : I) : Block :=
  ⟨![(2 - s.1) / 3, (1 + s.1) / 3, 0, 0], fun n => by
      fin_cases n <;> constructor <;> simp <;> linarith [s.2.1, s.2.2], by
    simp [Fin.sum_univ_four]; ring⟩

theorem permBlock_apply (π : Perm (Fin 4)) (q : Block) (n : Fin 4) :
    (permBlock π q).1 (π n) = q.1 n :=
  congrArg q.1 (π.symm_apply_apply n)

/-- A point of the link on a strand, by the distance from its first end. -/
def strandPoint (d : Dart g) (s : I) : D.link :=
  ⟨Quot.mk D.Glued (d.1, permBlock d.2.1 (edgeBase s), false),
    ⟨_, ⟨d.2.1 2, d.2.1 3, d.2.1.injective.ne (by decide), by rw [permBlock_apply]; simp [edgeBase],
      by rw [permBlock_apply]; simp [edgeBase]⟩, rfl⟩⟩

theorem continuous_strandPoint (d : Dart g) : Continuous (D.strandPoint d) := by
  refine (continuous_quot_mk.comp (continuous_const.prodMk
    (Continuous.prodMk ?_ continuous_const))).subtype_mk _
  refine Continuous.subtype_mk (continuous_pi fun n => ?_) _
  obtain ⟨n, rfl⟩ := d.2.1.surjective n
  simp only [Equiv.symm_apply_apply]
  fin_cases n <;> simp [edgeBase] <;> fun_prop

theorem strandPoint_back (d : Dart g) (s : I) :
    D.strandPoint d.back s = D.strandPoint d (σ s) := by
  refine Subtype.ext (congrArg (fun q => Quot.mk D.Glued (d.1, q, false))
    (Subtype.ext (funext fun n => ?_)))
  obtain ⟨n, rfl⟩ := d.2.1.surjective n
  show (edgeBase s).1 ((d.2.1 * (swap 0 1 * swap 2 3)).symm (d.2.1 n)) =
    (edgeBase (σ s)).1 (d.2.1.symm (d.2.1 n))
  rw [← Perm.inv_def, mul_inv_rev, mul_inv_rev, swap_inv, swap_inv, Perm.mul_apply, Perm.mul_apply,
    Perm.inv_def, symm_apply_apply]
  fin_cases n <;> simp [edgeBase, swap_apply_def, Fin.ext_iff] <;> ring

/-- The end of a strand is the start of the next. -/
theorem strandPoint_one (d : Dart g) : D.strandPoint d 1 = D.strandPoint (D.nextDart d) 0 := by
  refine Subtype.ext
      (D.mk_eq_mk_iff.2 (Or.inr ⟨d.2.1 1, by rw [permBlock_apply]; norm_num [edgeBase],
    rfl, Subtype.ext (funext fun n => ?_), Or.inr ?_⟩))
  · obtain ⟨n, rfl⟩ := (D.gluing (d.1, d.2.1 1) * d.2.1).surjective n
    simp only [acrossTriangle, permBlock, nextDart]
    split_ifs <;> simp only [← Perm.inv_def, mul_inv_rev, Perm.mul_apply, swap_inv, inv_one,
        Perm.one_apply] <;>
      simp only [Perm.inv_def, symm_apply_apply] <;>
      fin_cases n <;> norm_num [edgeBase, swap_apply_def, Fin.ext_iff] <;> rfl
  · refine ⟨D.gluing (d.1, d.2.1 1) (d.2.1 2), ?_⟩
    simp [acrossTriangle, permBlock, edgeBase]

/-- Two points of strands are equal only on the same or on following strands. -/
theorem strandPoint_eq_cases {d d' : Dart g} {s s' : I}
    (h : D.strandPoint d s = D.strandPoint d' s') :
    (d' = d ∧ s' = s) ∨ d' = d.back ∨
      ∃ e, (e = d ∧ s = 1 ∨ e = d.back ∧ s = 0) ∧
        (d' = D.nextDart e ∧ s' = 0 ∨ d' = (D.nextDart e).back ∧ s' = 1) := by
  have hbig : ∀ {s : I} {n}, 1 / 3 ≤ (edgeBase s).1 n → n = 0 ∨ n = 1 := by
    intro s n hn
    fin_cases n <;> simp [edgeBase] at hn ⊢ <;> linarith
  have hpair : ∀ v : Dart g, d'.1 = v.1 →
      1 / 3 ≤ (permBlock d'.2.1 (edgeBase s')).1 (v.2.1 0) →
      1 / 3 ≤ (permBlock d'.2.1 (edgeBase s')).1 (v.2.1 1) → d' = v ∨ d' = v.back := by
    intro v hv h₀ h₁
    rcases Dart.eq_or_eq_back hv.symm
      ((hbig h₀).imp (symm_apply_eq _).1 (symm_apply_eq _).1)
      ((hbig h₁).imp (symm_apply_eq _).1 (symm_apply_eq _).1) with e | e
    · exact Or.inl e.symm
    · exact Or.inr (by rw [e, Dart.back_back])
  rcases D.mk_eq_mk_iff.1 (congrArg Subtype.val h) with ⟨hv, hq, -⟩ | ⟨i, hi, hv, hq, -⟩
  · have hq' : ∀ n, (permBlock d'.2.1 (edgeBase s')).1 (d.2.1 n) = (edgeBase s).1 n := fun n => by
      rw [← show permBlock d.2.1 (edgeBase s) = permBlock d'.2.1 (edgeBase s') from hq,
        permBlock_apply]
    rcases hpair d hv.symm (by rw [hq']; simp [edgeBase]; linarith [s.2.2])
      (by rw [hq']; simp [edgeBase]; linarith [s.2.1]) with rfl | hd
    · refine Or.inl ⟨rfl, Subtype.ext ?_⟩
      have := hq' 1
      rw [permBlock_apply] at this
      simp [edgeBase] at this
      linarith
    · exact Or.inr (Or.inl hd)
  · obtain ⟨n, rfl⟩ := d.2.1.surjective i
    simp only [permBlock_apply] at hi
    obtain ⟨e, hes, hen, hev⟩ : ∃ e : Dart g, (e = d ∧ s = 1 ∨ e = d.back ∧ s = 0) ∧
        e.2.1 1 = d.2.1 n ∧ e.1 = d.1 := by
      fin_cases n <;> simp [edgeBase] at hi
      · exact ⟨d.back, Or.inr ⟨rfl, hi⟩, d.back_apply.2, rfl⟩
      · exact ⟨d, Or.inl ⟨rfl, Subtype.ext (by push_cast; linarith)⟩, rfl, rfl⟩
      all_goals norm_num at hi
    refine Or.inr (Or.inr ⟨e, hes, ?_⟩)
    have hσ : ∀ m, (permBlock d'.2.1 (edgeBase s')).1 (D.gluing (d.1, d.2.1 n) m) =
        (permBlock d.2.1 (edgeBase s)).1 m := fun m => by
      rw [← show permBlock (D.gluing (d.1, d.2.1 n)) (permBlock d.2.1 (edgeBase s)) =
        permBlock d'.2.1 (edgeBase s') from hq]
      exact permBlock_apply _ _ _
    have hfirst : (permBlock d'.2.1 (edgeBase s')).1 ((D.nextDart e).2.1 0) = 2 / 3 := by
      rw [(D.nextDart_apply e).1, hev, hen, hσ, permBlock_apply]; exact hi
    have hother : 1 / 3 ≤ (permBlock d'.2.1 (edgeBase s')).1 ((D.nextDart e).2.1 1) := by
      rw [(D.nextDart_apply e).2, hev, hen, hσ]
      rcases hes with ⟨rfl, -⟩ | ⟨rfl, -⟩
      · rw [permBlock_apply]; simp [edgeBase]; linarith [s.2.2]
      · rw [d.back_apply.1, permBlock_apply]; simp [edgeBase]; linarith [s.2.1]
    rcases hpair (D.nextDart e) (by
        show d'.1 = (D.partner (e.1, e.2.1 1)).1
        rw [hev, hen]; exact hv.symm) (by linarith) hother with rfl | rfl
    · rw [permBlock_apply] at hfirst
      simp [edgeBase] at hfirst
      exact Or.inl ⟨rfl, hfirst⟩
    · rw [← ((D.nextDart e).back_apply).2, permBlock_apply] at hfirst
      simp [edgeBase] at hfirst
      exact Or.inr ⟨rfl, Subtype.ext (by push_cast; linarith)⟩

/-- The closed curve through a strand. -/
def strandCycle (d : Dart g) : Set D.link :=
  {z | ∃ (m : ℤ) (s : I), D.strandPoint ((D.dartPerm ^ m) d) s = z}

theorem strandCycle_zpow (k : ℤ) (d : Dart g) :
    D.strandCycle ((D.dartPerm ^ k) d) = D.strandCycle d := by
  ext z
  refine ⟨fun ⟨m, s, h⟩ => ⟨m + k, s, by rw [zpow_add]; exact h⟩, fun ⟨m, s, h⟩ =>
    ⟨m - k, s, ?_⟩⟩
  rwa [← Perm.mul_apply, ← zpow_add, sub_add_cancel]

theorem strandCycle_back (d : Dart g) : D.strandCycle d.back = D.strandCycle d := by
  have h : ∀ d, D.strandCycle d.back ⊆ D.strandCycle d := by
    rintro d z ⟨m, s, rfl⟩
    exact ⟨-m, σ s, by rw [← D.strandPoint_back, D.nextDart_zpow_back, neg_neg]⟩
  exact (h d).antisymm (by simpa [Dart.back_back] using h d.back)

/-- Curves that meet are equal. -/
theorem strandCycle_eq_of_mem {d d' : Dart g} {z : D.link} (hz : z ∈ D.strandCycle d)
    (hz' : z ∈ D.strandCycle d') : D.strandCycle d = D.strandCycle d' := by
  obtain ⟨m, s, rfl⟩ := hz
  obtain ⟨m', s', hs⟩ := hz'
  have hnext : ∀ e : Dart g, D.strandCycle (D.nextDart e) = D.strandCycle e := fun e =>
    (zpow_one D.dartPerm ▸ D.strandCycle_zpow 1 e :)
  rw [← D.strandCycle_zpow m d, ← D.strandCycle_zpow m' d']
  rcases D.strandPoint_eq_cases hs.symm with ⟨e, -⟩ | e | ⟨e, he, he'⟩
  · rw [e]
  · rw [e, D.strandCycle_back]
  · rcases he with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> rcases he' with ⟨e, -⟩ | ⟨e, -⟩ <;>
      simp [e, hnext, D.strandCycle_back]

end FundamentalShadowLink

end
