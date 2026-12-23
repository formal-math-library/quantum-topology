import Canon.Braid.PlaneConfiguration
import Canon.Lemmas.Braid.DiscMotion.Class
import Canon.Published3.Braid.DiscMotion

/-!
# Tests of the mapping class of a motion of the punctures

* Every motion of the punctures has exactly one mapping class, and homotopic motions have the same.
* The class of the motion that rests is `1`, and motions one after the other multiply.
* The half turn has the class of the half twist or of its inverse, by its direction.
* Every mapping class of the punctured disc belongs to a motion.
* The half turn is the loop `Braid.halfTwistLoop` of the braid group of the plane, scaled.
-/

namespace Published3

namespace DiscMotionSanity

open Metric

variable {n : ℕ} {P : Finset (ball (0 : ℂ) 1)}
  {x y z : TopCat.configurationSpace (Fin n) (ball (0 : ℂ) 1)}

/-- A configuration of points of the open disc, as points of the plane. -/
def toConf (x : TopCat.configurationSpace (Fin n) (ball (0 : ℂ) 1)) : Braid.DiscConf n :=
  ⟨fun k => x.1 k, Subtype.val_injective.comp x.2, fun k => mem_ball_zero_iff.1 (x.1 k).2⟩

theorem continuous_toConf : Continuous (toConf (n := n)) :=
  Continuous.subtype_mk (continuous_pi fun k => continuous_subtype_val.comp
    ((continuous_apply k).comp continuous_induced_dom)) _

theorem range_toConf (h : Set.range x.1 = P) : Set.range (toConf x).1 = Braid.punctures P := by
  rw [Braid.punctures, ← h, ← Set.range_comp]
  rfl

/-- The mapping class, by an isotopy that follows the motion. -/
theorem isMotionClass_iff (hx : Set.range x.1 = P) (hy : Set.range y.1 = P) (γ : Path x y)
    (φ : Braid.DiscBraidGroup P) :
    IsMotionClass γ φ ↔ Braid.motionClass (range_toConf hx) (range_toConf hy)
      (γ.map continuous_toConf) = φ := by
  constructor
  · rintro ⟨-, F, h, hF, hF0, hFγ, hF1, rfl⟩
    have hf : Braid.Follows (fun t => (F t).1) (γ.map continuous_toConf) :=
      ⟨⟨hF, fun z => by rw [hF0]; rfl, fun t => (F t).2.1⟩, fun t k z hz => by
        rw [← Subtype.ext (a1 := Set.inclusion ball_subset_closedBall (x.1 k)) hz.symm]
        exact hFγ t k⟩
    rw [Braid.motionClass_eq_of_follows _ _ hf]
    exact congrArg _ (Subtype.ext hF1)
  · rintro rfl
    obtain ⟨φ, hφ⟩ := Braid.exists_follows (γ.map continuous_toConf)
    refine ⟨hx, fun t => ⟨φ t, hφ.1.boundary t, fun z => by simp [Braid.punctures]⟩,
      ⟨φ 1, hφ.mem_discHomeoGroup (range_toConf hx) (range_toConf hy)⟩, hφ.1.continuous,
      Subtype.ext (Homeomorph.ext hφ.1.zero), fun t k => hφ.2 t k _ rfl, rfl, ?_⟩
    exact (Braid.motionClass_eq_of_follows _ _ hφ).symm

/-- Property. A motion from one order of the punctures to another has exactly one mapping class. -/
theorem existsUnique_isMotionClass (hx : Set.range x.1 = P) (hy : Set.range y.1 = P)
    (γ : Path x y) : ∃! φ : Braid.DiscBraidGroup P, IsMotionClass γ φ := by
  simp only [isMotionClass_iff hx hy, existsUnique_eq']

/-- Property. Homotopic motions have the same mapping class. -/
theorem isMotionClass_congr (hx : Set.range x.1 = P) (hy : Set.range y.1 = P) {γ γ' : Path x y}
    (h : γ.Homotopic γ') (φ : Braid.DiscBraidGroup P) :
    IsMotionClass γ φ ↔ IsMotionClass γ' φ := by
  rw [isMotionClass_iff hx hy, isMotionClass_iff hx hy,
    Braid.motionClass_eq_of_homotopic _ _ (h.map ⟨toConf, continuous_toConf⟩)]

/-- Every order of the standard punctures has all of them. -/
theorem range_standardConfig (σ : Equiv.Perm (Fin n)) :
    Set.range (standardConfig σ).1 = Braid.standardPunctures n := by
  ext p
  simp only [Braid.standardPunctures, Set.Finite.coe_toFinset, Set.mem_preimage, Set.mem_range,
    standardConfig, Subtype.ext_iff]
  exact (σ.surjective.exists (p := fun j => (Braid.standardCoord n j : ℂ) = p)).symm

/-- Property. The mapping class of a homotopy class is that of each of its motions. -/
theorem motionClass_mk_eq_iff {σ τ : Equiv.Perm (Fin n)}
    (γ : Path (standardConfig σ) (standardConfig τ))
    (φ : Braid.DiscBraidGroup (Braid.standardPunctures n)) :
    motionClass (Path.Homotopic.Quotient.mk γ) = φ ↔ IsMotionClass γ φ := by
  have hu := existsUnique_isMotionClass (range_standardConfig σ) (range_standardConfig τ) γ
  obtain ⟨γ', hγ', h⟩ := Classical.epsilon_spec (p := fun φ => ∃ γ', Path.Homotopic.Quotient.mk γ' =
    Path.Homotopic.Quotient.mk γ ∧ IsMotionClass γ' φ) ⟨_, γ, rfl, hu.exists.choose_spec⟩
  have h' : IsMotionClass γ (motionClass (Path.Homotopic.Quotient.mk γ)) :=
    (isMotionClass_congr (range_standardConfig σ) (range_standardConfig τ)
      (Quotient.exact hγ') _).1 h
  exact ⟨fun e => e ▸ h', hu.unique h'⟩

/-- Property. The punctures at rest have the mapping class `1`. -/
theorem motionClass_refl (σ : Equiv.Perm (Fin n)) :
    motionClass (Path.Homotopic.Quotient.refl (standardConfig σ)) = 1 := by
  have h := range_standardConfig σ
  refine (motionClass_mk_eq_iff _ _).2 ((isMotionClass_iff h h _ _).2 ?_)
  exact Braid.motionClass_refl _

/-- Property. The mapping class of two motions one after the other is the product of their classes,
with that of the first motion on the right. -/
theorem motionClass_trans {σ τ υ : Equiv.Perm (Fin n)}
    (q : Path.Homotopic.Quotient (standardConfig σ) (standardConfig τ))
    (q' : Path.Homotopic.Quotient (standardConfig τ) (standardConfig υ)) :
    motionClass (q.trans q') = motionClass q' * motionClass q := by
  have hσ := range_standardConfig σ
  have hτ := range_standardConfig τ
  have hυ := range_standardConfig υ
  induction q using Path.Homotopic.Quotient.ind with | mk γ => ?_
  induction q' using Path.Homotopic.Quotient.ind with | mk γ' => ?_
  refine (motionClass_mk_eq_iff (γ.trans γ') _).2 ((isMotionClass_iff hσ hυ _ _).2 ?_)
  rw [Path.map_trans, Braid.motionClass_trans _ (range_toConf hτ)]
  congr 1
  · exact ((isMotionClass_iff hτ hυ _ _).1 ((motionClass_mk_eq_iff _ _).1 rfl))
  · exact ((isMotionClass_iff hσ hτ _ _).1 ((motionClass_mk_eq_iff _ _).1 rfl))

/-- The turned punctures, by the twist of the disc. -/
theorem turned_eq_rotate (i : Fin (n - 1)) (θ : ℝ) (j : Fin n) :
    turned i θ j = DiscTwist.rotate (Braid.standardMid n i) (2 / (n + 1)) θ
      (Braid.standardCoord n j) := by
  have hn : (0 : ℝ) < 2 / ((n : ℝ) + 1) := by positivity
  rw [turned]
  split_ifs with h
  · have h1 : |2 * ((j : ℝ) - i) - 1| = 1 := by
      rcases h with h | h <;> rw [h] <;> norm_num
    rw [DiscTwist.rotate_of_le_half hn, mul_comm]
    rw [Braid.norm_standardCoord_sub_standardMid, h1]
    exact (by field_simp : 1 / ((n : ℝ) + 1) = _).le
  · exact (Braid.rotate_standardCoord_of_ne n (fun e => h (.inl e)) (fun e => h (.inr e)) hn
      (Braid.two_div_le_three_div n) θ).symm

/-- Value. The counterclockwise half turn has the class of the half twist, the clockwise one has the
inverse class, in whatever order the punctures are labelled. -/
theorem motionClass_halfTurn (i : Fin (n - 1)) (b : Bool) (σ : Equiv.Perm (Fin n)) :
    motionClass (Path.Homotopic.Quotient.mk (halfTurn i b σ)) =
      if b then (QuotientGroup.mk (Braid.halfTwist n i) : Braid.DiscBraidGroup _)
      else (QuotientGroup.mk (Braid.halfTwist n i) : Braid.DiscBraidGroup _)⁻¹ := by
  refine (motionClass_mk_eq_iff _ _).2
    ((isMotionClass_iff (range_standardConfig _) (range_standardConfig _) _ _).2 ?_)
  rw [Braid.motionClass_eq_of_range_eq _ _ (Braid.range_stdConf n σ) (Braid.range_stdConf n _)
    (γ' := Braid.rotPath n i b σ) fun t => congrArg Set.range (funext fun k => ?_),
    Braid.motionClass_rotPath]
  · cases b <;> rfl
  · refine (turned_eq_rotate i _ (σ k)).trans ?_
    rw [Braid.rotPath_apply, Braid.rotPoint]
    cases b <;> simp

/-- Homeomorphisms of the punctured disc with the same class move the punctures in the same way. -/
theorem apply_eq_of_mk_eq {f g : Braid.discHomeoGroup P}
    (h : (QuotientGroup.mk f : Braid.DiscBraidGroup P) = QuotientGroup.mk g)
    {p : closedBall (0 : ℂ) 1} (hp : (p : ℂ) ∈ Braid.punctures P) : f.1 p = g.1 p := by
  obtain ⟨F, hF0, hF1, hF⟩ :=
    Homeomorph.isotopicThrough_iff.1 (Homeomorph.mk_eq_mk_iff_isotopicThrough.1 h)
  obtain ⟨w, -, hw⟩ := (isPreconnected_univ (α := unitInterval)).eqOn_const_of_mapsTo
    (f := fun t => (F (t, p) : ℂ)) (T := Braid.punctures P) (P.finite_toSet.image _).isDiscrete
    (continuous_subtype_val.comp (F.continuous.comp (Continuous.prodMk_left p))).continuousOn
    (fun t _ => by
      obtain ⟨k, hk, hkF⟩ := hF t
      show (F (t, p) : ℂ) ∈ _
      rw [← hkF]
      exact (hk.2 p).2 hp) ⟨p, hp⟩
  rw [← hF0, ← hF1]
  exact Subtype.ext ((hw (Set.mem_univ 0)).trans (hw (Set.mem_univ 1)).symm)

/-- Non-example. The class of a half turn is not `1`, since two punctures have changed places. -/
theorem motionClass_halfTurn_ne_one (i : Fin (n - 1)) (b : Bool) (σ : Equiv.Perm (Fin n)) :
    motionClass (Path.Homotopic.Quotient.mk (halfTurn i b σ)) ≠ 1 := by
  have hm : (Braid.standardCoord n i : ℂ) ∈ Braid.punctures (Braid.standardPunctures n) :=
    Braid.mem_punctures_standardPunctures.2 ⟨⟨i, by omega⟩, rfl⟩
  have h : (QuotientGroup.mk (Braid.halfTwist n i) : Braid.DiscBraidGroup _) ≠
      QuotientGroup.mk 1 := fun h => by
    have h1 := congrArg Subtype.val (apply_eq_of_mk_eq h
      (p := ⟨_, ball_subset_closedBall (standardConfig 1 |>.1 ⟨i, by omega⟩).2⟩) hm)
    have h2 := (Braid.rotate_standardCoord_left n i le_rfl Complex.exp_pi_mul_I).symm.trans h1
    exact absurd (standardCoord_injective n (Complex.ofReal_injective h2)) (by simp)
  rw [motionClass_halfTurn]
  cases b
  · simpa using h
  · simpa using h

/-- Property. Every mapping class of the disc with the standard punctures is the class of a motion
that starts from the punctures in their natural order. -/
theorem exists_motionClass_eq (φ : Braid.DiscBraidGroup (Braid.standardPunctures n)) :
    ∃ (τ : Equiv.Perm (Fin n))
      (q : Path.Homotopic.Quotient (standardConfig 1) (standardConfig τ)), motionClass q = φ := by
  induction φ using QuotientGroup.induction_on with | H h => ?_
  obtain ⟨b, hb, γ, -, hγ⟩ := Braid.exists_path_motionClass_eq h (Braid.range_stdConf n 1)
  choose τ hτ using fun k => Braid.mem_punctures_standardPunctures.1 (hb ▸ Set.mem_range_self k)
  have hinj : Function.Injective τ := fun j k e => b.2.1 (by rw [← hτ j, ← hτ k, e])
  obtain ⟨τ, rfl⟩ : ∃ σ : Equiv.Perm (Fin n), b = Braid.stdConf n σ :=
    ⟨Equiv.ofBijective τ (Finite.injective_iff_bijective.1 hinj),
      Subtype.ext (funext fun k => (hτ k).symm)⟩
  let ofConf (c : Braid.DiscConf n) : TopCat.configurationSpace (Fin n) (ball (0 : ℂ) 1) :=
    ⟨fun k => ⟨c.1 k, mem_ball_zero_iff.2 (c.2.2 k)⟩,
      fun _ _ h => c.2.1 (congrArg Subtype.val h)⟩
  have hc : Continuous ofConf := continuous_induced_rng.2 (continuous_pi fun k =>
    Continuous.subtype_mk ((continuous_apply k).comp continuous_subtype_val) _)
  let γ' : Path (standardConfig 1) (standardConfig τ) := γ.map hc
  exact ⟨τ, .mk γ', (motionClass_mk_eq_iff γ' _).2
    ((isMotionClass_iff (range_standardConfig 1) (range_standardConfig τ) γ' _).2 hγ)⟩

/-- Value. Halfway through the counterclockwise half turn the punctures `i` and `i + 1` are straight
below and straight above their midpoint. -/
theorem halfTurn_half (i : Fin (n - 1)) :
    ((halfTurn i true 1 ⟨1 / 2, by norm_num, by norm_num⟩).1 ⟨i, by omega⟩ : ℂ) =
        Braid.standardMid n i - Complex.I / (n + 1) ∧
      ((halfTurn i true 1 ⟨1 / 2, by norm_num, by norm_num⟩).1 ⟨i + 1, by omega⟩ : ℂ) =
        Braid.standardMid n i + Complex.I / (n + 1) := by
  have he : Complex.exp ((((if true then 1 else -1) * Real.pi * (1 / 2) : ℝ) : ℂ) * Complex.I) =
      Complex.I := by
    simp [← div_eq_mul_inv, Complex.exp_pi_div_two_mul_I]
  have hn : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast n.succ_ne_zero
  constructor
  · refine (if_pos (.inl rfl)).trans ?_
    rw [he, Equiv.Perm.one_apply, Braid.standardCoord, Braid.standardMid]
    push_cast
    field_simp
    ring
  · refine (if_pos (.inr rfl)).trans ?_
    rw [he, Equiv.Perm.one_apply, Braid.standardCoord, Braid.standardMid]
    push_cast
    field_simp
    ring

/-- Property. The half turn is the loop `Braid.halfTwistLoop` of the braid group of the plane, whose
points `1, …, n` are brought to the standard punctures by a change of scale. -/
theorem halfTwistLoop_eq (i : Fin (n - 1)) (t : unitInterval) :
    ∃ h, Braid.halfTwistLoop i t = UnorderedConfigurationSpace.mk
      ⟨fun k => (((n : ℂ) + 1) * ((halfTurn i true 1 t).1 k : ℂ) + (n + 1)) / 2, h⟩ := by
  have hk : Braid.halfTwistPoints i t =
      fun k => (((n : ℂ) + 1) * ((halfTurn i true 1 t).1 k : ℂ) + (n + 1)) / 2 := funext fun k => by
    have hn : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast n.succ_ne_zero
    show _ = (((n : ℂ) + 1) * turned i _ k + (n + 1)) / 2
    unfold turned Braid.halfTwistPoints
    split_ifs
    all_goals first
      | omega
      | contradiction
      | simp only [Braid.standardCoord, Braid.standardMid, Braid.slot, *]
        push_cast
        field_simp
        ring_nf
  exact ⟨hk ▸ Braid.halfTwistPoints_injective i t, congrArg UnorderedConfigurationSpace.mk
    (Subtype.ext hk)⟩

end DiscMotionSanity

end Published3
