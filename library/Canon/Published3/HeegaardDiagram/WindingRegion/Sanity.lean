import Canon.Lemmas.Links3.Surface.TorusAnnulus
import Canon.Published3.HeegaardDiagram.WindingRegion
import Canon.Published3.Surface.DehnTwistAlong

/-!
# Tests for winding a longitude around a meridian

The wound longitude crosses the meridian once and each radius of the region as often as it is
wound. It is the image of the longitude under a power of a Dehn twist. The standard diagram on the
torus has a winding region.
-/

namespace Published3.WindingRegionSanity

open Set Real

variable {S : Type*} [TopologicalSpace S] {g : ℕ} {α β : Fin g → Circle → S} {m : Fin g}
  {l : Circle → S} {W : Circle × ℝ → S}

omit [TopologicalSpace S] in
/-- In the region the radius is replaced by the spiral. -/
theorem windingFamily_of_eq (hW : Function.Injective W) (n : ℤ) {u : Circle} {t : ℝ}
    (ht : t ∈ Icc (-1 : ℝ) 1) (hu : l u = W (1, t)) :
    windingFamily W α m l n m u = W (Circle.exp (π * n * (1 + t)), t) := by
  have hi : Function.Injective fun t : Icc (-1 : ℝ) 1 => W (1, t) := fun s t hst =>
    Subtype.ext congr(Prod.snd $(hW hst))
  rw [windingFamily, Function.update_self, Function.comp_apply, hu]
  exact hi.extend_apply _ _ ⟨t, ht⟩

omit [TopologicalSpace S] in
/-- Outside the region the longitude is kept. -/
theorem windingFamily_of_ne (n : ℤ) {u : Circle} (hu : ∀ t ∈ Icc (-1 : ℝ) 1, l u ≠ W (1, t)) :
    windingFamily W α m l n m u = l u := by
  rw [windingFamily, Function.update_self, Function.comp_apply]
  exact Function.extend_apply' _ _ _ fun ⟨t, ht⟩ => hu t t.2 ht.symm

omit [TopologicalSpace S] in
/-- Law. The longitude is kept at the ends of the radius, where it enters and leaves the region. -/
theorem windingFamily_of_abs_eq_one (hW : Function.Injective W) (n : ℤ) {u : Circle} {t : ℝ}
    (ht : |t| = 1) (hu : l u = W (1, t)) : windingFamily W α m l n m u = l u := by
  rw [windingFamily_of_eq hW n (abs_le.1 ht.le) hu, hu]
  rcases eq_or_eq_neg_of_abs_eq ht with rfl | rfl
  · rw [show π * n * (1 + 1) = n * (2 * π) by ring, Circle.periodic_exp.int_mul_eq,
      Circle.exp_zero]
  · simp

omit [TopologicalSpace S] in
/-- Value. A longitude that is wound an odd number of times crosses the meridian at the opposite
point. -/
theorem windingFamily_of_eq_core (hW : Function.Injective W) (n : ℤ) {u : Circle}
    (hu : l u = W (1, 0)) : windingFamily W α m l n m u = W ((-1) ^ n, 0) := by
  have h : Circle.exp π = -1 := Subtype.ext (by simp)
  rw [windingFamily_of_eq hW n (by simp) hu, ← h, ← Circle.exp_intCast_mul, add_zero, mul_one,
    mul_comm]

/-- The parametrisation of the region is injective. -/
theorem injective (h : IsWindingRegion α β m l W) : Function.Injective W :=
  h.isAnnularNeighbourhood.1.injective

/-- Law. The wound longitude crosses the meridian once. -/
theorem existsUnique_crossing (h : IsWindingRegion α β m l W) (n : ℤ) :
    ∃! u, windingFamily W α m l n m u ∈ range (α m) := by
  have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := by simp
  obtain ⟨u, hu⟩ := (h.mem_longitude_iff 1 0 h0).2 rfl
  refine ⟨u, ?_, fun v hv => h.isEmbedding.injective (Eq.trans ?_ hu.symm)⟩
  · simp only
    rw [windingFamily_of_eq (injective h) n h0 hu, h.isAnnularNeighbourhood.2]
    exact mem_range_self _
  · obtain ⟨z, hz⟩ := hv
    rw [← h.isAnnularNeighbourhood.2] at hz
    by_cases hv : ∀ t ∈ Icc (-1 : ℝ) 1, l v ≠ W (1, t)
    · rw [windingFamily_of_ne n hv] at hz
      rw [(h.mem_longitude_iff z 0 h0).1 ⟨v, hz.symm⟩] at hz
      exact absurd hz.symm (hv 0 h0)
    · push Not at hv
      obtain ⟨t, ht, hv⟩ := hv
      rw [windingFamily_of_eq (injective h) n ht hv] at hz
      obtain rfl : (0 : ℝ) = t := congr(Prod.snd $(injective h hz))
      exact hv

/-- Law. The wound longitude misses the other circles `α i`, as the longitude does. -/
theorem disjoint_windingFamily (h : IsWindingRegion α β m l W) (n : ℤ) {i : Fin g} (hi : i ≠ m) :
    Disjoint (range (windingFamily W α m l n m)) (range (α i)) := by
  refine disjoint_left.2 ?_
  rintro _ ⟨u, rfl⟩ hu
  by_cases hl : ∀ t ∈ Icc (-1 : ℝ) 1, l u ≠ W (1, t)
  · rw [windingFamily_of_ne n hl] at hu
    exact disjoint_left.1 (h.disjoint i hi) (mem_range_self u) hu
  · push Not at hl
    obtain ⟨t, ht, hl⟩ := hl
    rw [windingFamily_of_eq (injective h) n ht hl] at hu
    exact h.notMem_alpha i hi _ t ht hu

/-- Law. Winding the longitude `n` times adds `n` crossings with a circle `β i` that crosses the
meridian once. -/
theorem ncard_crossings (h : IsWindingRegion α β m l W) {i : Fin g} {w : Circle}
    (hw : ∀ z, α m z ∈ range (β i) ↔ z = w) (n : ℕ) :
    ({u | windingFamily W α m l n m u ∈ range (β i)} \ l ⁻¹' range (β i)).ncard = n := by
  obtain ⟨x, rfl⟩ := Circle.exp_surjective w
  obtain ⟨θ, hθ, e⟩ := Circle.periodic_exp.exists_mem_Ico₀ two_pi_pos x
  have hθ0 : 0 < θ := hθ.1.lt_of_ne fun h0 => h.notMem_beta i ((hw 1).2 (by simp [e, ← h0]))
  have hπ := pi_pos
  have ht (k : ℕ) (hk : k < n) : (θ + 2 * π * k) / (π * n) - 1 ∈ Icc (-1 : ℝ) 1 := by
    have hn : (0 : ℝ) < n := by exact_mod_cast hk.pos
    have hk' : (k : ℝ) + 1 ≤ n := by exact_mod_cast hk
    refine ⟨?_, ?_⟩
    · have : 0 ≤ (θ + 2 * π * k) / (π * n) := by positivity
      linarith
    · rw [sub_le_iff_le_add, div_le_iff₀ (by positivity)]
      nlinarith [hθ.2]
  choose! u hu using fun k (hk : k < n) => (h.mem_longitude_iff 1 _ (ht k hk)).2 rfl
  refine (ncard_congr (s := (Finset.range n : Set ℕ)) (fun k _ => u k) ?_ ?_ ?_).symm.trans
    ((ncard_coe_finset _).trans (Finset.card_range n))
  · intro k hk
    have hk := Finset.mem_range.1 (Finset.mem_coe.1 hk)
    have hn : (0 : ℝ) < n := by exact_mod_cast hk.pos
    refine ⟨?_, ?_⟩
    · rw [mem_ofPred_eq, windingFamily_of_eq (injective h) n (ht k hk) (hu k hk),
        h.mem_beta_iff i _ _ (ht k hk), hw, e, Circle.exp_eq_exp]
      refine ⟨k, ?_⟩
      push_cast
      field_simp
      ring
    · rw [mem_preimage, hu k hk, h.mem_beta_iff i _ _ (ht k hk)]
      exact h.notMem_beta i
  · intro k j hk hj hkj
    have hk := Finset.mem_range.1 (Finset.mem_coe.1 hk)
    have hn : (0 : ℝ) < n := by exact_mod_cast hk.pos
    have h1 := (hu k hk).symm.trans ((congrArg l hkj).trans
      (hu j (Finset.mem_range.1 (Finset.mem_coe.1 hj))))
    have h2 : (θ + 2 * π * k) / (π * n) - 1 = (θ + 2 * π * j) / (π * n) - 1 :=
      congr(Prod.snd $(injective h h1))
    field_simp at h2
    exact_mod_cast (show (k : ℝ) = j by nlinarith)
  · rintro v ⟨hv, hv'⟩
    by_cases hl : ∀ t ∈ Icc (-1 : ℝ) 1, l v ≠ W (1, t)
    · rw [mem_ofPred_eq, windingFamily_of_ne n hl] at hv
      exact absurd hv hv'
    push Not at hl
    obtain ⟨t, ht', hl⟩ := hl
    rw [mem_ofPred_eq, windingFamily_of_eq (injective h) n ht' hl, h.mem_beta_iff i _ _ ht', hw, e,
      Circle.exp_eq_exp] at hv
    obtain ⟨k, hk⟩ := hv
    push_cast at hk
    have h1 : 0 ≤ k := by
      by_contra! h1
      have h1 : (k : ℝ) + 1 ≤ 0 := by exact_mod_cast h1
      have : 0 ≤ π * n * (1 + t) := mul_nonneg (by positivity) (by linarith [ht'.1])
      nlinarith [hθ.2]
    lift k to ℕ using h1
    have h2 : k < n := by
      by_contra! h2
      have h2 : (n : ℝ) ≤ k := by exact_mod_cast h2
      have : π * n * (1 + t) ≤ π * n * 2 :=
        mul_le_mul_of_nonneg_left (by linarith [ht'.2]) (by positivity)
      push_cast at hk
      nlinarith
    have hn : (0 : ℝ) < n := by exact_mod_cast h2.pos
    refine ⟨k, Finset.mem_coe.2 (Finset.mem_range.2 h2), h.isEmbedding.injective ?_⟩
    rw [hu k h2, hl]
    congr 2
    push_cast at hk
    field_simp
    linarith

/-- The orbit of a point under the powers of a homeomorphism. -/
theorem zpow_apply {f : S ≃ₜ S} {c : ℤ → S} (hc : ∀ n, f (c n) = c (n + 1)) (n : ℤ) :
    (f ^ n) (c 0) = c n := by
  induction n using Int.induction_on with
  | zero => rfl
  | succ n ih => rw [add_comm, zpow_one_add, Homeomorph.mul_apply, ih, hc, add_comm]
  | pred n ih =>
    rw [sub_eq_neg_add, zpow_add, zpow_neg_one, Homeomorph.mul_apply, ih, Homeomorph.inv_apply,
      Homeomorph.symm_apply_eq, hc, neg_add_cancel_comm]

/-- Law. A homeomorphism that turns the region once is a Dehn twist along the meridian, and the
longitude wound `n` times is its image under the `n`-th power. -/
theorem windingFamily_eq_zpow (h : IsWindingRegion α β m l W) {f : S ≃ₜ S}
    (hf : ∀ z, ∀ t ∈ Icc (-1 : ℝ) 1, f (W (z, t)) = W (Circle.exp (π * (1 + t)) * z, t))
    (hf' : ∀ x ∉ W '' univ ×ˢ Icc (-1 : ℝ) 1, f x = x) :
    IsDehnTwistAlong (α m) f ∧ ∀ n : ℤ, windingFamily W α m l n m = ⇑(f ^ n) ∘ l := by
  refine ⟨⟨fun p => W (p.2, 2 * p.1 - 1), ?_, fun z => ?_, fun t z => ?_, fun x hx => ?_⟩,
    fun n => funext fun u => ?_⟩
  · have hc : Continuous fun p : unitInterval × Circle => (p.2, 2 * (p.1 : ℝ) - 1) := by fun_prop
    refine h.isAnnularNeighbourhood.1.isEmbedding.comp (hc.isClosedEmbedding fun p q hpq => ?_).1
    simp only [Prod.mk.injEq] at hpq
    exact Prod.ext (Subtype.ext (by linarith [hpq.2])) hpq.1
  · rw [← h.isAnnularNeighbourhood.2]
    norm_num
  · have ht : 2 * (t : ℝ) - 1 ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [t.2.1], by linarith [t.2.2]⟩
    rw [hf z _ ht]
    congr 4
    ring
  · refine hf' x fun ⟨⟨z, t⟩, ⟨_, ht⟩, hx'⟩ => hx ⟨(⟨(t + 1) / 2, by linarith [ht.1], by
      linarith [ht.2]⟩, z), ?_⟩
    change W (z, 2 * ((t + 1) / 2) - 1) = x
    rw [← hx', mul_div_cancel₀ _ two_ne_zero, add_sub_cancel_right]
  by_cases hu : ∀ t ∈ Icc (-1 : ℝ) 1, l u ≠ W (1, t)
  · rw [windingFamily_of_ne n hu]
    have h1 : f (l u) = l u := hf' _ fun ⟨⟨z, t⟩, ⟨_, ht⟩, hx⟩ => by
      obtain rfl := (h.mem_longitude_iff z t ht).1 ⟨u, hx.symm⟩
      exact hu t ht hx.symm
    exact (zpow_apply (c := fun _ => l u) (fun _ => h1) n).symm
  · push Not at hu
    obtain ⟨t, ht, hu⟩ := hu
    have h1 := zpow_apply (c := fun n => W (Circle.exp (π * n * (1 + t)), t)) (fun n => by
      rw [hf _ t ht, ← Circle.exp_add]
      push_cast
      congr 3
      ring) n
    rw [windingFamily_of_eq (injective h) n ht hu, ← h1, Function.comp_apply, hu]
    simp

/-- Example. The standard diagram on the torus. -/
theorem isWindingRegion_torus : IsWindingRegion (fun (_ : Fin 1) z => ((1 : Circle), z))
    (fun _ u => (u, -1)) 0 (fun u => (u, 1)) fun p => (Circle.exp (arctan p.2), p.1) := by
  have h1 : (-1 : Circle) ≠ 1 := fun h => by
    have := congrArg (Subtype.val : Circle → ℂ) h
    norm_num at this
  refine ⟨⟨isOpenEmbedding_torusAnnulus, fun z => by simp⟩,
    fun i hi => absurd (Subsingleton.elim i 0) hi, fun _ z t _ => ?_,
    isEmbedding_prodMkLeft _, fun z t _ => ?_, fun _ ⟨u, hu⟩ => h1 congr(Prod.snd $hu),
    fun i hi => absurd (Subsingleton.elim i 0) hi⟩
  · exact ⟨fun ⟨u, hu⟩ => ⟨1, congrArg (Prod.mk 1) congr(Prod.snd $hu)⟩,
      fun ⟨u, hu⟩ => ⟨_, congrArg (Prod.mk _) congr(Prod.snd $hu)⟩⟩
  · exact ⟨fun ⟨u, hu⟩ => congr(Prod.snd $hu.symm), fun hz => ⟨_, congrArg (Prod.mk _) hz.symm⟩⟩

/-- Example. The meridian is not a longitude. -/
theorem not_isWindingRegion : ¬ IsWindingRegion α β m (α m) W := by
  intro h
  have h1 := (h.mem_longitude_iff (-1) 0 (by simp)).1 ⟨-1, (h.isAnnularNeighbourhood.2 _).symm⟩
  have h2 := congrArg (Subtype.val : Circle → ℂ) h1
  norm_num at h2

end Published3.WindingRegionSanity
