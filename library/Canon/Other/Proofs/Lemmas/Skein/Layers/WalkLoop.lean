import Canon.Other.Proofs.Lemmas.Skein.FramedLink.CyclicPieces
import Canon.Other.Proofs.Lemmas.Skein.Layers.WalkState

/-!
# The knot of a closed walk

The strands and chords of the diagram of a closed walk of `N` steps, taken in the order of the
walk, are run through by one loop, the `j`-th on the interval `[j / 2N, (j + 1) / 2N]`. Its
projection is immersed, and where two of its points lie over one point they are on two chords, the
later one higher.
-/

noncomputable section

open Set Function Canon.ChordCalculus
open scoped Manifold ContDiff
open Fin.NatCast

namespace Canon.Skein.BandModel.ClosedWalk

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F]
  {o : ManifoldOrientation I F} {G : BandData F} (w : ClosedWalk G) (above : Bool)

/-- The strand of a step, for `false`, or the chord after it, for `true`. -/
def walkPiece (k : Fin (w.size + 1) × Bool) (τ : ℝ) :
    TangentBundle (I.prod 𝓘(ℝ)) (F × openUnitInterval) :=
  if k.2 then G.chordPoint I (w.layout above) (w.state above) (w.exitPort above k.1) τ
  else G.strandPoint I (w.layout above) (w.state above) (w.exitPort above k.1).1
    (if (w.step k.1).2 then τ else 1 - τ)

/-- The piece after another in the order of the walk. -/
def walkNext : Equiv.Perm (Fin (w.size + 1) × Bool) where
  toFun k := if k.2 then (k.1 + 1, false) else (k.1, true)
  invFun k := if k.2 then (k.1, false) else (k.1 - 1, true)
  left_inv k := by obtain ⟨i, _ | _⟩ := k <;> simp
  right_inv k := by obtain ⟨i, _ | _⟩ := k <;> simp

open Classical in
/-- The loop through the strands and chords in the order of the walk, from the first strand. -/
def walkLoop (t : ℝ) : TangentBundle (I.prod 𝓘(ℝ)) (F × openUnitInterval) :=
  IsPieceFamily.loop w.walkNext (fun k a => w.walkPiece I above k a.2) (0, false) (0, t)

omit [TopologicalSpace F] in
/-- Two steps on: the same kind of piece of the next step. -/
lemma walkNext_iterate_two_mul (m : ℕ) (k : Fin (w.size + 1) × Bool) :
    (⇑w.walkNext)^[2 * m] k = (k.1 + m, k.2) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2 * (m + 1) = 2 * m + 1 + 1 by ring, iterate_succ_apply', iterate_succ_apply', ih]
    obtain ⟨i, _ | _⟩ := k <;>
      simp only [walkNext, Equiv.coe_fn_mk, if_true, Bool.false_eq_true, if_false, Nat.cast_succ,
        add_assoc]

omit [TopologicalSpace F] in
/-- An odd number of steps changes the kind of piece. -/
lemma walkNext_iterate_two_mul_add_one (m : ℕ) :
    (⇑w.walkNext)^[2 * m + 1] ((0, false) : Fin (w.size + 1) × Bool) =
      ((m : Fin (w.size + 1)), true) := by
  rw [iterate_succ_apply', walkNext_iterate_two_mul]
  simp [walkNext]

omit [TopologicalSpace F] in
/-- The walk has one cycle of twice as many pieces as steps. -/
lemma minimalPeriod_walkNext :
    minimalPeriod w.walkNext (0, false) = 2 * (w.size + 1) := by
  have h : ∀ n, (⇑w.walkNext)^[n] (0, false) = (0, false) ↔ 2 * (w.size + 1) ∣ n := fun n => by
    obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' n
    · rw [walkNext_iterate_two_mul, Nat.mul_dvd_mul_iff_left (by norm_num), Prod.mk.injEq,
        zero_add, Fin.natCast_eq_zero]
      simp
    · rw [walkNext_iterate_two_mul_add_one]
      refine iff_of_false (by simp) fun hd => ?_
      have := (dvd_mul_right 2 _).trans hd
      omega
  exact Nat.dvd_antisymm
    (IsPeriodicPt.minimalPeriod_dvd ((h _).2 dvd_rfl))
    ((h _).1 (isPeriodicPt_minimalPeriod w.walkNext (0, false)))

omit [FiniteDimensional ℝ E] [IsManifold I ∞ F] in
/-- The loop of a walk is periodic. -/
lemma periodic_walkLoop : Periodic (w.walkLoop I above) 1 :=
  IsPieceFamily.periodic_loop _ 0

variable {I} (hG : IsBandGraph o G)
include hG

/-- The pieces of a walk form a family of pieces. -/
lemma isPieceFamily_walk :
    IsPieceFamily w.walkNext fun k (a : ℝ × ℝ) => w.walkPiece I above k a.2 := by
  set Λ := w.layout above
  set l := w.state above
  have hl : IsState (fun s => (G.sideSquare s : ℕ)) l := w.isState above
  have hΛ : G.IsAdmissible Λ l := w.isAdmissible above hG.width_pos
  set A : Set (Port (Fin G.numEdges)) := range (w.exitPort above)
  have hA : ∀ p ∈ A, p ∈ ends l := by rintro _ ⟨i, rfl⟩; exact w.exitPort_mem above i
  have hAp : ∀ p ∈ A, partner (mate l p) ∈ A := by
    rintro _ ⟨i, rfl⟩
    refine ⟨i + 1, ?_⟩
    rw [w.mate_exitPort]
    simp [entryPort, partner]
  have hAm : ∀ p ∈ ends l, p ∈ A ↔ mate l p ∉ A := by
    intro p hp
    obtain ⟨i, rfl | rfl⟩ := mem_ends_state.1 hp
    · refine iff_of_true ⟨i, rfl⟩ ?_
      rw [w.mate_exitPort]
      rintro ⟨j, hj⟩
      exact exitPort_ne_entryPort _ _ hj
    · refine iff_of_false ?_ (fun hn => hn ?_)
      · rintro ⟨j, hj⟩; exact exitPort_ne_entryPort _ _ hj
      · have := (hl.mate_spec (w.exitPort_mem above (i - 1))).2.1
        rw [w.mate_exitPort, sub_add_cancel] at this
        exact this ▸ ⟨i - 1, rfl⟩
  let f : Fin (w.size + 1) × Bool → A × Bool := fun k =>
    if k.2 then (⟨w.exitPort above k.1, k.1, rfl⟩, false)
    else (⟨w.exitPort above (k.1 - 1), k.1 - 1, rfl⟩, true)
  have hfinj : Injective f := by
    rintro ⟨i, _ | _⟩ ⟨j, _ | _⟩ h <;> simp [f, Subtype.ext_iff] at h
    · simpa using exitPort_injective h
    · simpa using exitPort_injective h
  have hP : ∀ k τ, G.piece I Λ l A (f k) τ = w.walkPiece I above k τ := by
    rintro ⟨i, _ | _⟩ τ
    · simp only [f, BandData.piece, walkPiece, Bool.false_eq_true, if_false, if_true, l, Λ,
        w.mate_exitPort, sub_add_cancel]
      cases h : (w.step i).2 <;> simp [entryPort, exitPort, partner, h]
    · rfl
  have hf : ∀ k, f (w.walkNext k) = G.pieceSucc l A hAp (f k) := by
    rintro ⟨i, _ | _⟩
    · simp only [f, walkNext, Equiv.coe_fn_mk, BandData.pieceSucc, Bool.false_eq_true, if_false,
        if_true, l, Prod.mk.injEq, and_true, Subtype.ext_iff, w.mate_exitPort, sub_add_cancel]
      simp [entryPort, partner]
    · simp [f, walkNext, BandData.pieceSucc]
  have h := isPieceFamily (I := I) (Λs := fun _ => Λ)
    ⟨fun _ => contDiff_const, fun _ => contDiff_const, fun _ => contDiff_const,
      fun _ => contDiff_const, contDiff_const⟩ (fun _ => hΛ) hl hG hA hAm hAp
    (Equiv.ofBijective _ (BandData.bijective_pieceSucc hl hA hAp)) fun _ => rfl
  refine ⟨fun k => ?_, fun k s τ hτ => ?_, fun k s τ hτ => ?_, fun s k k' σ hσ τ hτ he => ?_⟩
  · simpa only [hP] using h.smooth (f k)
  · have := h.next (f k) s τ hτ
    rwa [Equiv.ofBijective_apply, ← hf, hP, hP] at this
  · rw [← hP k τ, ← show (fun u => (G.piece I Λ l A (f k) u).proj) =
      fun u => (w.walkPiece I above k u).proj from funext fun u => by rw [hP]]
    exact h.independent (f k) s τ hτ
  · obtain ⟨h1, h2⟩ := h.injective s (f k) (f k') σ hσ τ hτ (by simpa only [hP] using he)
    exact ⟨hfinj h1, h2⟩

/-- On each interval of the `2N` the loop is one piece. -/
lemma walkLoop_eq (j : ℕ) {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) :
    w.walkLoop I above ((j + τ) / (2 * (w.size + 1) : ℕ)) =
      w.walkPiece I above ((⇑w.walkNext)^[j] (0, false)) τ := by
  have hk : ((2 * (w.size + 1) : ℕ) : ℝ) ≠ 0 := by positivity
  simp only [walkLoop, IsPieceFamily.loop, w.minimalPeriod_walkNext, mul_div_cancel₀ _ hk]
  rcases eq_or_lt_of_le hτ.2 with rfl | h1
  · have hfl : ⌊(j : ℝ) + 1⌋ = ((j + 1 : ℕ) : ℤ) := by
      rw [Int.floor_add_one, Int.floor_natCast]; push_cast; ring
    have hfr : Int.fract ((j : ℝ) + 1) = 0 := by simp
    rw [hfl, hfr, zpow_natCast, Equiv.Perm.coe_pow, iterate_succ_apply']
    have := (w.isPieceFamily_walk (I := I) above hG).next ((⇑w.walkNext)^[j] (0, false)) 0 0
      (by norm_num)
    simpa using this.symm
  · rw [show (j : ℝ) + τ = ((j : ℤ) : ℝ) + τ by push_cast; ring, Int.floor_intCast_add,
      Int.fract_intCast_add, Int.floor_eq_zero_iff.2 ⟨hτ.1, h1⟩, add_zero,
      Int.fract_eq_self.2 ⟨hτ.1, h1⟩, zpow_natCast, Equiv.Perm.coe_pow]

/-- Each parameter of a period is at a time of one piece. -/
lemma exists_walkLoop_eq {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) :
    ∃ j < 2 * (w.size + 1), ∃ τ ∈ Ico (0 : ℝ) 1, t = ((j : ℕ) + τ) / (2 * (w.size + 1) : ℕ) ∧
      w.walkLoop I above t = w.walkPiece I above ((⇑w.walkNext)^[j] (0, false)) τ := by
  set K : ℝ := ((2 * (w.size + 1) : ℕ) : ℝ) with hK
  have hK0 : 0 < K := by positivity
  refine ⟨⌊K * t⌋₊, (Nat.floor_lt (by nlinarith [ht.1])).2 ?_, Int.fract (K * t),
    ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩, ?_, ?_⟩
  · nlinarith [ht.2]
  · rw [eq_div_iff hK0.ne', Int.fract, natCast_floor_eq_intCast_floor (by nlinarith [ht.1]),
      mul_comm]
    ring
  · rw [← w.walkLoop_eq above hG _ ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, Int.fract,
      natCast_floor_eq_intCast_floor (by nlinarith [ht.1]), add_sub_cancel,
      mul_div_cancel_left₀ _ hK0.ne']

/-- The loop of a walk is smooth. -/
lemma contMDiff_walkLoop : ContMDiff 𝓘(ℝ) (I.prod 𝓘(ℝ)).tangent ∞ (w.walkLoop I above) :=
  ((w.isPieceFamily_walk above hG).contMDiff_loop (0, false)).comp
    (contDiff_prodMk_right (0 : ℝ)).contMDiff

/-- A knot runs along the loop of a walk through the framed points of its layout. -/
theorem exists_walkLink :
    ∃ L : FramedLink (I.prod 𝓘(ℝ)) (F × openUnitInterval), L.numComponents = 1 ∧
      (∀ i, L.band i = w.walkLoop I above) ∧
      L.support = G.supportSet I (w.layout above) (w.state above) := by
  have h := w.isPieceFamily_walk (I := I) above hG
  have hband : IsFramedLinkBand fun (_ : Fin 1) t => w.walkLoop I above t := by
    refine ⟨fun _ => w.contMDiff_walkLoop above hG, fun _ => w.periodic_walkLoop I above,
      fun i j a b hab => ⟨Subsingleton.elim i j, ?_⟩, fun _ t => ?_⟩
    · simp only [walkLoop, IsPieceFamily.loop] at hab
      obtain ⟨hpq, hfr⟩ := h.injective 0 _ _ _ ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩ _
        ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩ hab
      set k := minimalPeriod w.walkNext (0, false) with hk
      set B := ⌊(k : ℝ) * b⌋
      set A := ⌊(k : ℝ) * a⌋
      have hdvd : (k : ℤ) ∣ B - A := by
        refine (MulAction.zpow_smul_eq_iff_minimalPeriod_dvd (a := w.walkNext)
          (b := ((0 : Fin (w.size + 1)), false))).1 ?_
        rw [Equiv.Perm.smul_def, sub_eq_neg_add, zpow_add, Equiv.Perm.mul_apply, ← hpq,
          ← Equiv.Perm.mul_apply, ← zpow_add, neg_add_cancel, zpow_zero, Equiv.Perm.one_apply]
      obtain ⟨q, hq⟩ := hdvd
      refine ⟨q, mul_left_cancel₀ (Nat.cast_ne_zero.2
        (IsPieceFamily.minimalPeriod_pos w.walkNext (0, false)).ne' : (k : ℝ) ≠ 0) ?_⟩
      have hq' : (B : ℝ) - A = k * q := by exact_mod_cast hq
      have hfr' : (k : ℝ) * a - A = (k : ℝ) * b - B := hfr
      linear_combination -hfr' + hq'
    · exact (h.isBandAt_loop (0, false) 0 t).independent
  refine ⟨⟨1, _, hband⟩, rfl, fun _ => rfl, ?_⟩
  show (⋃ _i : Fin 1, range fun t => w.walkLoop I above t) = _
  rw [iUnion_const]
  refine subset_antisymm (range_subset_iff.2 fun t => ?_) (iUnion₂_subset fun p hp => ?_)
  · rw [← (w.periodic_walkLoop I above).sub_int_mul_eq (x := t) ⌊t⌋, mul_one]
    obtain ⟨j, -, τ, hτ, -, he⟩ := w.exists_walkLoop_eq (I := I) above hG
      (t := t - ⌊t⌋) ⟨Int.fract_nonneg t, Int.fract_lt_one t⟩
    rw [he]
    generalize (⇑w.walkNext)^[j] (0, false) = k
    obtain ⟨i, _ | _⟩ := k
    · refine mem_iUnion₂.2 ⟨_, w.exitPort_mem above i, .inr ⟨_, ?_, rfl⟩⟩
      cases (w.step i).2 <;> simp <;> constructor <;> linarith [hτ.1, hτ.2]
    · exact mem_iUnion₂.2 ⟨_, w.exitPort_mem above i, .inl ⟨τ, Ico_subset_Icc_self hτ, rfl⟩⟩
  · have hmem : ∀ (k : Fin (w.size + 1) × Bool), ∀ τ ∈ Icc (0 : ℝ) 1,
        w.walkPiece I above k τ ∈ range (w.walkLoop I above) := by
      rintro ⟨i, b⟩ τ hτ
      refine ⟨(((2 * (i : ℕ) + if b then 1 else 0 : ℕ) : ℝ) + τ) / (2 * (w.size + 1) : ℕ), ?_⟩
      rw [w.walkLoop_eq above hG _ hτ]
      cases b
      · simp only [Bool.false_eq_true, if_false, add_zero, walkNext_iterate_two_mul]
        simp
      · simp only [if_true, walkNext_iterate_two_mul_add_one]
        simp
    have hstrand : ∀ i, ∀ τ ∈ Icc (0 : ℝ) 1, G.strandPoint I (w.layout above) (w.state above)
        (w.exitPort above i).1 τ ∈ range (w.walkLoop I above) := fun i τ hτ => by
      cases h2 : (w.step i).2
      · have := hmem (i, false) (1 - τ) ⟨by linarith [hτ.2], by linarith [hτ.1]⟩
        simpa [walkPiece, h2] using this
      · have := hmem (i, false) τ hτ
        simpa [walkPiece, h2] using this
    have hl : IsState (fun s => (G.sideSquare s : ℕ)) (w.state above) := w.isState above
    obtain ⟨i, rfl | rfl⟩ := mem_ends_state.1 hp
    · refine union_subset (image_subset_iff.2 fun τ hτ => hmem (i, true) τ hτ)
        (image_subset_iff.2 fun τ hτ => hstrand i τ hτ)
    · refine union_subset (image_subset_iff.2 fun τ hτ => ?_)
        (image_subset_iff.2 fun τ hτ => hstrand i τ hτ)
      show G.chordPoint I (w.layout above) (w.state above) (w.entryPort above i) τ ∈
        range (w.walkLoop I above)
      rw [← sub_add_cancel i 1, ← w.mate_exitPort above (i - 1),
        (w.isAdmissible above hG.width_pos).chordPoint_mate hl (w.exitPort_mem above _)]
      exact hmem (i - 1, true) (1 - τ) ⟨by linarith [hτ.2], by linarith [hτ.1]⟩

/-- The projection of the loop of a walk is immersed. -/
lemma curveVelocity_walkLoop_ne_zero (t : ℝ) :
    curveVelocity I (fun u => (w.walkLoop I above u).proj.1) t ≠ 0 := by
  obtain ⟨L, hn, hband, -⟩ := w.exists_walkLink (I := I) above hG
  have hli := L.isFramedLinkBand.independent ⟨0, by omega⟩ t
  rw [hband] at hli
  have hd : MDifferentiableAt 𝓘(ℝ) (I.prod 𝓘(ℝ)) (fun u => (w.walkLoop I above u).proj) t :=
    ((Bundle.contMDiff_proj (TangentSpace (I.prod 𝓘(ℝ)))).comp
      (w.contMDiff_walkLoop above hG)).mdifferentiableAt (by simp)
  intro h0
  have hv : (curveVelocity (I.prod 𝓘(ℝ)) (fun u => (w.walkLoop I above u).proj) t : E × ℝ).1 =
      0 := by
    have h1 : curveVelocity I (fun u => (w.walkLoop I above u).proj.1) t =
        mfderiv (I.prod 𝓘(ℝ)) I Prod.fst (w.walkLoop I above t).proj
          (curveVelocity (I.prod 𝓘(ℝ)) (fun u => (w.walkLoop I above u).proj) t) := by
      show mfderiv 𝓘(ℝ) I (Prod.fst ∘ fun u => (w.walkLoop I above u).proj) t (1 : ℝ) = _
      rw [mfderiv_comp t mdifferentiableAt_fst hd]
      rfl
    rw [mfderiv_fst, h0] at h1
    exact h1.symm
  have hw : ((w.walkLoop I above t).2 : E × ℝ) = ((0 : E), (1 : ℝ)) := by
    have hb : ∀ k τ, ((w.walkPiece I above k τ).2 : E × ℝ) = ((0 : E), (1 : ℝ)) := by
      rintro ⟨i, _ | _⟩ τ <;> rfl
    exact hb _ _
  obtain ⟨a, ha⟩ : ∃ a : ℝ,
      (curveVelocity (I.prod 𝓘(ℝ)) (fun u => (w.walkLoop I above u).proj) t : E × ℝ) =
        ((0 : E), a) := ⟨_, Prod.ext hv rfl⟩
  have h2 : (1 : ℝ) • ((0 : E), a) + (-a) • ((0 : E), (1 : ℝ)) = 0 := by simp
  have := (LinearIndependent.pair_iff.1 hli 1 (-a)
    ((congrArg₂ (fun x y : E × ℝ => (1 : ℝ) • x + (-a) • y) ha hw).trans h2)).1
  exact one_ne_zero this

/-- Where two points of a period of the loop of a walk lie over one point they are on chords, the
later one higher. -/
lemma walkLoop_order {a b : ℝ} (ha : a ∈ Ico (0 : ℝ) 1) (hb : b ∈ Ico (0 : ℝ) 1) (hab : a < b)
    (he : (w.walkLoop I above a).proj.1 = (w.walkLoop I above b).proj.1) :
    1 ≤ a * (2 * (w.size + 1) : ℕ) ∧
      (w.walkLoop I above a).proj.2 < (w.walkLoop I above b).proj.2 := by
  set Λ := w.layout above
  set l := w.state above
  have hl : IsState (fun s => (G.sideSquare s : ℕ)) l := w.isState above
  have hΛ : G.IsAdmissible Λ l := w.isAdmissible above hG.width_pos
  set A : Set (Port (Fin G.numEdges)) := range (w.exitPort above)
  have hA : ∀ p ∈ A, p ∈ ends l := by rintro _ ⟨i, rfl⟩; exact w.exitPort_mem above i
  have hAp : ∀ p ∈ A, partner (mate l p) ∈ A := by
    rintro _ ⟨i, rfl⟩
    exact ⟨i + 1, by rw [w.mate_exitPort]; simp [entryPort, partner]⟩
  have hAm : ∀ p ∈ ends l, p ∈ A ↔ mate l p ∉ A := by
    intro p hp
    obtain ⟨i, rfl | rfl⟩ := mem_ends_state.1 hp
    · refine iff_of_true ⟨i, rfl⟩ ?_
      rw [w.mate_exitPort]
      rintro ⟨j, hj⟩
      exact exitPort_ne_entryPort _ _ hj
    · refine iff_of_false ?_ (fun hn => hn ?_)
      · rintro ⟨j, hj⟩; exact exitPort_ne_entryPort _ _ hj
      · have := (hl.mate_spec (w.exitPort_mem above (i - 1))).2.1
        rw [w.mate_exitPort, sub_add_cancel] at this
        exact this ▸ ⟨i - 1, rfl⟩
  obtain ⟨j, hj, σ, hσ, rfl, hj'⟩ := w.exists_walkLoop_eq (I := I) above hG ha
  obtain ⟨j', hj'₀, τ, hτ, rfl, hj''⟩ := w.exists_walkLoop_eq (I := I) above hG hb
  rw [hj', hj''] at he ⊢
  have hK : (0 : ℝ) < ((2 * (w.size + 1) : ℕ) : ℝ) := by positivity
  have hab' : (j : ℝ) + σ < j' + τ := (div_lt_div_iff_of_pos_right hK).1 hab
  have hidx : ∀ m, m < 2 * (w.size + 1) → ∃ i : Fin (w.size + 1),
      (m = 2 * (i : ℕ) ∧ (⇑w.walkNext)^[m] (0, false) = (i, false)) ∨
        (m = 2 * (i : ℕ) + 1 ∧ (⇑w.walkNext)^[m] (0, false) = (i, true)) := by
    intro m hm
    obtain ⟨q, rfl | rfl⟩ := Nat.even_or_odd' m
    · exact ⟨⟨q, by omega⟩, .inl ⟨rfl, by
        rw [walkNext_iterate_two_mul, zero_add]
        exact congrArg (·, false) (Fin.ext (Fin.val_cast_of_lt (by omega)))⟩⟩
    · exact ⟨⟨q, by omega⟩, .inr ⟨rfl, by
        rw [walkNext_iterate_two_mul_add_one]
        exact congrArg (·, true) (Fin.ext (Fin.val_cast_of_lt (by omega)))⟩⟩
  have hstrand : ∀ (i : Fin (w.size + 1)) τ, w.walkPiece I above (i, false) τ =
      G.strandPoint I Λ l (mate l (w.exitPort above (i - 1))).1
        (if (mate l (w.exitPort above (i - 1))).2 then 1 - τ else τ) := fun i τ => by
    rw [w.mate_exitPort, sub_add_cancel]
    cases h : (w.step i).2 <;> simp [walkPiece, entryPort, exitPort, partner, h, Λ, l]
  obtain ⟨i, ⟨rfl, hi⟩ | ⟨rfl, hi⟩⟩ := hidx j hj <;>
    obtain ⟨i', ⟨rfl, hi'⟩ | ⟨rfl, hi'⟩⟩ := hidx j' hj'₀ <;> rw [hi, hi'] at he ⊢
  · exfalso
    rw [hstrand, hstrand] at he
    obtain ⟨h1, rfl⟩ := hΛ.strand_strand hl hG hA hAm hAp ⟨_, rfl⟩ ⟨_, rfl⟩ hσ hτ he
    rw [sub_left_inj.1 (exitPort_injective h1)] at hab'
    exact lt_irrefl _ hab'
  · rw [hstrand] at he
    exact (hΛ.chord_strand hl hG hA hAm ⟨_, rfl⟩ ⟨_, rfl⟩ hτ hσ he.symm).elim
  · rw [hstrand] at he
    exact (hΛ.chord_strand hl hG hA hAm ⟨_, rfl⟩ ⟨_, rfl⟩ hσ hτ he).elim
  · refine ⟨?_, ?_⟩
    · rw [div_mul_cancel₀ _ hK.ne']; push_cast; linarith
          [hσ.1, (Nat.cast_nonneg (i : ℕ) : (0:ℝ) ≤ _)]
    rcases hΛ.chord_chord_fst hl hG hA hAm ⟨i, rfl⟩ ⟨i', rfl⟩ hσ hτ he with
      ⟨h1, rfl⟩ | ⟨-, -, hxy, hlt⟩
    · rw [exitPort_injective h1] at hab'
      exact absurd hab' (lt_irrefl _)
    have hii : (i : ℕ) < i' := by
      rcases lt_trichotomy (i : ℕ) i' with h | h | h
      · exact h
      · obtain rfl : i = i' := Fin.ext h
        exfalso
        have hcy : σ = τ := by
          rcases hΛ.chord_chord_fst hl hG hA hAm ⟨i, rfl⟩ ⟨i, rfl⟩ hσ hτ he with h' | ⟨-, h4, -⟩
          · exact h'.2
          · simp at h4
        exact lt_irrefl _ (hcy ▸ hab')
      · have : ((i' : ℕ) : ℝ) + 1 ≤ (i : ℕ) := by exact_mod_cast h
        push_cast at hab'
        linarith [hσ.1, hτ.2]
    have hz : ∀ i τ, (((w.walkPiece I above (i, true) τ).proj).2 : ℝ) =
        G.chordHeight Λ (w.exitPort above i) (G.chordCurve Λ (w.exitPort above i)
          (mate l (w.exitPort above i)) τ) := fun i τ =>
      verticalPoint_snd _ (hΛ.chordHeight_mem (w.exitPort_mem above _) _) _
    rw [← Subtype.coe_lt_coe, hz, hz]
    simp only [BandData.chordHeight]
    rw [← hxy]
    simp only [Λ, layout, chordIndex_exitPort]
    gcongr
    exact levelShare_pos hlt

end Canon.Skein.BandModel.ClosedWalk
