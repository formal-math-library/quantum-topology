import Canon.Other.Proofs.Lemmas.TQFT.Extended.SideShift
import Canon.Other.Proofs.TQFT.Extended.Relabelling

/-!
# Diffeomorphisms glued along a curve in the plane

A diffeomorphism of 2-bordisms along relabellings is glued from two pieces, one to the left and one
to the right of a curve `t = c s`, if both keep height and time near the curve and agree there.
-/

open Set Filter Topology
open scoped ContDiff

noncomputable section

namespace Canon

open SignedSubmanifold

variable {ε : Type*} [InvolutiveNeg ε] {X X' Y Y' Z Z' : BordismPoints ε}
  {M N : MooreBordism X Y} {M' N' : MooreBordism X' Y'}

namespace TwoBordism

/-- The height-and-time-keeping map given by a relabelling at both ends has its boundary. -/
theorem hasBoundary_of_exact {S : TwoBordism M N} {F : SurfaceAmbient → SurfaceAmbient}
    {α : M.Relabelling M'} {β : N.Relabelling N'} {R : ℝ}
    (h₁ : EqOn F (Prod.map id α.toFun)
      (S.toSubmanifold.carrier ∩ {q | q.1 < -R ∨ R < |q.2.1|}))
    (h₂ : EqOn F (Prod.map id β.toFun)
      (S.toSubmanifold.carrier ∩ {q | R < q.1 ∨ R < |q.2.1|})) :
    HasBoundary F S.toSubmanifold.carrier α.toFun β.toFun := by
  obtain ⟨R₀, h₀⟩ := S.exists_add_mem
  obtain ⟨δ, hδ, hl⟩ := S.exists_left
  obtain ⟨Rr, hr⟩ := S.exists_right
  set R₁ := max (max R R₀) (max (max Rr M.length) 0)
  have hR₁ : R ≤ R₁ ∧ R₀ ≤ R₁ ∧ Rr ≤ R₁ ∧ M.length ≤ R₁ ∧ 0 ≤ R₁ := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp [R₁]
  -- far out in time the map is one bijection of positions
  have hright : ∀ p ∈ S.toSubmanifold.carrier, R₁ < p.2.1 →
      F p = (p.1, (p.2.1, α.target.toFun p.2.2)) := fun p hp h => by
    have hu := ((hr p ⟨trivial, show Rr < p.2.1 by linarith, trivial⟩).1.1 hp).2.2
    rw [h₁ ⟨hp, Or.inr (lt_abs.2 (Or.inl (by linarith)))⟩]
    exact Prod.ext rfl (α.toFun_of_length_le
      ((M.mem_iff_of_length_le (show M.length ≤ p.2.1 by linarith)).1.2 ⟨trivial, hu⟩)
      (show M.length ≤ p.2.1 by linarith))
  have hleft : ∀ p ∈ S.toSubmanifold.carrier, p.2.1 < -R₁ →
      F p = (p.1, (p.2.1, α.source.toFun p.2.2)) := fun p hp h => by
    have hu := ((hl p ⟨trivial, show p.2.1 < δ by linarith, trivial⟩).1.1 hp).2.2
    rw [h₁ ⟨hp, Or.inr (lt_abs.2 (Or.inr (by linarith)))⟩]
    exact Prod.ext rfl (α.toFun_of_nonpos
      ((M.mem_iff_of_neg (show p.2.1 ≤ 0 by linarith)).1.2 ⟨trivial, hu⟩)
      (show p.2.1 ≤ 0 by linarith))
  refine ⟨⟨-R, fun p hp => h₁ ⟨hp.1, Or.inl hp.2⟩⟩, ⟨R, fun p hp => h₂ ⟨hp.1, Or.inl hp.2⟩⟩,
    ⟨R₁, fun p hp h => ?_⟩, fun R' => ⟨max R₁ |R'|, fun p hp => ⟨fun h => ?_, fun h => ?_⟩⟩⟩
  · rcases lt_abs.1 h with h' | h'
    · rw [hright p hp h']
    · rw [hleft p hp (by linarith)]
  · have h' : R₁ < p.2.1 := (le_max_left _ _).trans_lt h
    refine ⟨show R' < (F p).2.1 by
      rw [hright p hp h']
      exact (le_abs_self R').trans_lt ((le_max_right _ _).trans_lt h), fun a ha => ?_⟩
    rw [hright _ ((h₀ p hp a).1 (by linarith) ha) (show R₁ < (p + a • (0, (1, 0))).2.1 by
      simp; linarith), hright p hp h']
    simp
  · have h' : p.2.1 < -R₁ := h.trans_le (neg_le_neg (le_max_left _ _))
    refine ⟨show (F p).2.1 < -R' by
      rw [hleft p hp h']
      exact h.trans_le (neg_le_neg ((le_abs_self R').trans (le_max_right _ _))), fun a ha => ?_⟩
    rw [hleft _ ((h₀ p hp a).2 (by linarith) ha) (show (p + a • (0, (1, 0))).2.1 < -R₁ by
      simp; linarith), hleft p hp h']
    simp

/-- The inverse of a map given by relabellings outside a box is given by their inverses there. -/
theorem exists_exact_inverse {S : TwoBordism M N} {T : TwoBordism M' N'}
    {F G : SurfaceAmbient → SurfaceAmbient}
    (hGF : LeftInvOn G F S.toSubmanifold.carrier) {α : M.Relabelling M'} {β : N.Relabelling N'}
    {R : ℝ}
    (h₁ : EqOn F (Prod.map id α.toFun)
      (S.toSubmanifold.carrier ∩ {q | q.1 < -R ∨ R < |q.2.1|}))
    (h₂ : EqOn F (Prod.map id β.toFun)
      (S.toSubmanifold.carrier ∩ {q | R < q.1 ∨ R < |q.2.1|})) :
    ∃ R', R ≤ R' ∧
      EqOn G (Prod.map id α.invFun)
        (T.toSubmanifold.carrier ∩ {q | q.1 < -R' ∨ R' < |q.2.1|}) ∧
      EqOn G (Prod.map id β.invFun)
        (T.toSubmanifold.carrier ∩ {q | R' < q.1 ∨ R' < |q.2.1|}) := by
  obtain ⟨δ, hδ, hSl⟩ := S.exists_left
  obtain ⟨δ', hδ', hTl⟩ := T.exists_left
  obtain ⟨RS, hSr⟩ := S.exists_right
  obtain ⟨RT, hTr⟩ := T.exists_right
  obtain ⟨aS, haS⟩ := S.exists_below
  obtain ⟨aT, haT⟩ := T.exists_below
  obtain ⟨bS, hbS⟩ := S.exists_above
  obtain ⟨bT, hbT⟩ := T.exists_above
  set R' := max (max R 0) (max (max (max RS RT) (max bS bT))
    (max (max (-aS) (-aT)) (max M.length N.length)))
  have hR : R ≤ R' ∧ 0 ≤ R' ∧ RS ≤ R' ∧ RT ≤ R' ∧ bS ≤ R' ∧ bT ≤ R' ∧ -aS ≤ R' ∧ -aT ≤ R' ∧
      M.length ≤ R' ∧ N.length ≤ R' := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [R']
  -- far out in time, a point of a curve between the middle objects gives one of the surface
  have hsides : ∀ {A : MooreBordism X Y} {A' : MooreBordism X' Y'} (γ : A.Relabelling A'),
      A.length ≤ R' → ∀ q ∈ T.toSubmanifold.carrier, R' < |q.2.1| →
        q.2 ∈ A'.toSubmanifold.carrier ∧
          (q.1, γ.invFun q.2) ∈ S.toSubmanifold.carrier := by
    intro A A' γ hA q hq h
    have hA' : A'.length ≤ R' := γ.length_eq ▸ hA
    rcases lt_abs.1 h with h' | h'
    · have hm : q.2 ∈ A'.toSubmanifold.carrier :=
        (A'.mem_iff_of_length_le (show A'.length ≤ q.2.1 by linarith)).1.2 ⟨trivial,
          ((hTr q ⟨trivial, show RT < q.2.1 by linarith, trivial⟩).1.1 hq).2.2⟩
      have hp := γ.isSignedMap_invFun.1 hm
      have ht := γ.fst_invFun hm
      refine ⟨hm, (hSr (q.1, γ.invFun q.2) ⟨trivial, show RS < (γ.invFun q.2).1 by
          rw [ht]; linarith, trivial⟩).1.2
        ⟨trivial, trivial, ?_⟩⟩
      exact ((A.mem_iff_of_length_le (show A.length ≤ (γ.invFun q.2).1 by
        rw [ht]; linarith)).1.1 hp).2
    · have hm : q.2 ∈ A'.toSubmanifold.carrier :=
        (A'.mem_iff_of_neg (show q.2.1 ≤ 0 by linarith)).1.2 ⟨trivial,
          ((hTl q ⟨trivial, show q.2.1 < δ' by linarith, trivial⟩).1.1 hq).2.2⟩
      have hp := γ.isSignedMap_invFun.1 hm
      have ht := γ.fst_invFun hm
      refine ⟨hm, (hSl (q.1, γ.invFun q.2) ⟨trivial, show (γ.invFun q.2).1 < δ by
          rw [ht]; linarith, trivial⟩).1.2
        ⟨trivial, trivial, ?_⟩⟩
      exact ((A.mem_iff_of_neg (show (γ.invFun q.2).1 ≤ 0 by rw [ht]; linarith)).1.1 hp).2
  refine ⟨R', hR.1, ?_, ?_⟩
  · rintro q ⟨hq, hqR⟩
    obtain ⟨hm, hp⟩ : q.2 ∈ M'.toSubmanifold.carrier ∧
        (q.1, α.invFun q.2) ∈ S.toSubmanifold.carrier := by
      rcases hqR with h | h
      · have hm := ((haT q (show q.1 < aT by linarith)).1.1 hq).2
        exact ⟨hm, (haS (q.1, α.invFun q.2) (show q.1 < aS by linarith)).1.2
          ⟨trivial, α.isSignedMap_invFun.1 hm⟩⟩
      · exact hsides α hR.2.2.2.2.2.2.2.2.1 q hq h
    have e := h₁ (x := (q.1, α.invFun q.2)) ⟨hp, hqR.imp
      (fun h => show q.1 < -R by linarith)
      fun h => show R < |(α.invFun q.2).1| by rw [α.fst_invFun hm]; linarith⟩
    simp only [Prod.map, id, α.right_inv hm] at e
    calc G q = G (F (q.1, α.invFun q.2)) := by rw [e]
      _ = Prod.map id α.invFun q := hGF hp
  · rintro q ⟨hq, hqR⟩
    obtain ⟨hm, hp⟩ : q.2 ∈ N'.toSubmanifold.carrier ∧
        (q.1, β.invFun q.2) ∈ S.toSubmanifold.carrier := by
      rcases hqR with h | h
      · have hm := ((hbT q (show bT < q.1 by linarith)).1.1 hq).2
        exact ⟨hm, (hbS (q.1, β.invFun q.2) (show bS < q.1 by linarith)).1.2
          ⟨trivial, β.isSignedMap_invFun.1 hm⟩⟩
      · exact hsides β hR.2.2.2.2.2.2.2.2.2 q hq h
    have e := h₂ (x := (q.1, β.invFun q.2)) ⟨hp, hqR.imp
      (fun h => show R < q.1 by linarith)
      fun h => show R < |(β.invFun q.2).1| by rw [β.fst_invFun hm]; linarith⟩
    simp only [Prod.map, id, β.right_inv hm] at e
    calc G q = G (F (q.1, β.invFun q.2)) := by rw [e]
      _ = Prod.map id β.invFun q := hGF hp

variable {A A' B B' : SignedSubmanifold ε 2 SurfaceAmbient} {c : ℝ → ℝ} {η : ℝ}

/-- Pieces to the left and to the right of a curve glue to a diffeomorphism along relabellings. -/
theorem isDiffeomorphicAlong_of_pieces {α : M.Relabelling M'} {β : N.Relabelling N'}
    {U : TwoBordism M N} {U' : TwoBordism M' N'} (hc : Continuous c) (hη : 0 < η)
    (hA : AgreeOn (leftOfCurve fun s => c s + η) U.toSubmanifold A)
    (hB : AgreeOn (rightOfCurve fun s => c s - η) U.toSubmanifold B)
    (hA' : AgreeOn (leftOfCurve fun s => c s + η) U'.toSubmanifold A')
    (hB' : AgreeOn (rightOfCurve fun s => c s - η) U'.toSubmanifold B')
    {f f' g g' : SurfaceAmbient → SurfaceAmbient} (hf : IsSignedMap f A A')
    (hf' : IsSignedMap f' A' A) (hg : IsSignedMap g B B') (hg' : IsSignedMap g' B' B)
    (hff : LeftInvOn f' f A.carrier) (hff' : LeftInvOn f f' A'.carrier)
    (hgg : LeftInvOn g' g B.carrier) (hgg' : LeftInvOn g g' B'.carrier)
    (kf : ∀ q ∈ A.carrier, c q.1 - η < q.2.1 → (f q).1 = q.1 ∧ (f q).2.1 = q.2.1)
    (kf' : ∀ q ∈ A'.carrier, c q.1 - η < q.2.1 → (f' q).1 = q.1 ∧ (f' q).2.1 = q.2.1)
    (kg : ∀ q ∈ B.carrier, q.2.1 < c q.1 + η → (g q).1 = q.1 ∧ (g q).2.1 = q.2.1)
    (kg' : ∀ q ∈ B'.carrier, q.2.1 < c q.1 + η → (g' q).1 = q.1 ∧ (g' q).2.1 = q.2.1)
    (hband : ∀ q ∈ U.toSubmanifold.carrier, c q.1 - η < q.2.1 → q.2.1 < c q.1 + η → f q = g q)
    {R : ℝ}
    (hbot : ∀ q ∈ U.toSubmanifold.carrier, (q.1 < -R ∨ R < |q.2.1|) →
      (q.2.1 ≤ c q.1 → f q = Prod.map id α.toFun q) ∧
      (c q.1 < q.2.1 → g q = Prod.map id α.toFun q))
    (htop : ∀ q ∈ U.toSubmanifold.carrier, (R < q.1 ∨ R < |q.2.1|) →
      (q.2.1 ≤ c q.1 → f q = Prod.map id β.toFun q) ∧
      (c q.1 < q.2.1 → g q = Prod.map id β.toFun q)) :
    IsDiffeomorphicAlong α.toDiffeo β.toDiffeo U U' := by
  classical
  set L := leftOfCurve fun s => c s + η
  set Rt := rightOfCurve fun s => c s - η
  have hcov : ∀ q : SurfaceAmbient, q ∈ L ∨ q ∈ Rt := fun q =>
    (lt_or_ge q.2.1 (c q.1 + η)).imp id fun h => show c q.1 - η < q.2.1 by linarith
  have mL : ∀ q ∈ U.toSubmanifold.carrier, q ∈ L → q ∈ A.carrier := fun q hq h => (hA q h).1.1 hq
  have mR : ∀ q ∈ U.toSubmanifold.carrier, q ∈ Rt → q ∈ B.carrier := fun q hq h => (hB q h).1.1 hq
  have mL' : ∀ q ∈ U'.toSubmanifold.carrier, q ∈ L → q ∈ A'.carrier :=
    fun q hq h => (hA' q h).1.1 hq
  have mR' : ∀ q ∈ U'.toSubmanifold.carrier, q ∈ Rt → q ∈ B'.carrier :=
    fun q hq h => (hB' q h).1.1 hq
  -- each map keeps its side of the curve
  have keepL : ∀ {C C' : Set SurfaceAmbient} {h h' : SurfaceAmbient → SurfaceAmbient},
      MapsTo h C C' → LeftInvOn h' h C →
      (∀ q ∈ C', c q.1 - η < q.2.1 → (h' q).1 = q.1 ∧ (h' q).2.1 = q.2.1) →
      ∀ q ∈ C, q ∈ L → h q ∈ L := by
    intro C C' h h' hm hl hk q hq hqL
    by_contra hne
    have hge : c (h q).1 + η ≤ (h q).2.1 := not_lt.1 hne
    obtain ⟨e₁, e₂⟩ := hk _ (hm hq) (by linarith)
    rw [hl hq] at e₁ e₂
    rw [← e₁, ← e₂] at hge
    exact absurd (show q.2.1 < c q.1 + η from hqL) (not_lt.2 hge)
  have keepR : ∀ {C C' : Set SurfaceAmbient} {h h' : SurfaceAmbient → SurfaceAmbient},
      MapsTo h C C' → LeftInvOn h' h C →
      (∀ q ∈ C', q.2.1 < c q.1 + η → (h' q).1 = q.1 ∧ (h' q).2.1 = q.2.1) →
      ∀ q ∈ C, q ∈ Rt → h q ∈ Rt := by
    intro C C' h h' hm hl hk q hq hqR
    by_contra hne
    have hle : (h q).2.1 ≤ c (h q).1 - η := not_lt.1 hne
    obtain ⟨e₁, e₂⟩ := hk _ (hm hq) (by linarith)
    rw [hl hq] at e₁ e₂
    rw [← e₁, ← e₂] at hle
    exact absurd (show c q.1 - η < q.2.1 from hqR) (not_lt.2 hle)
  have hband' : ∀ q ∈ U'.toSubmanifold.carrier, c q.1 - η < q.2.1 → q.2.1 < c q.1 + η →
      f' q = g' q := by
    intro q hq h₁ h₂
    have hqA := mL' q hq h₂
    obtain ⟨e₁, e₂⟩ := kf' q hqA h₁
    have hp : f' q ∈ U.toSubmanifold.carrier := by
      refine (hA _ ?_).1.2 (hf'.1 hqA)
      show (f' q).2.1 < c (f' q).1 + η
      rwa [e₁, e₂]
    have e := hband _ hp (by rwa [e₁, e₂]) (by rwa [e₁, e₂])
    rw [hff' hqA] at e
    calc f' q = g' (g (f' q)) := (hgg (mR _ hp (show c (f' q).1 - η < (f' q).2.1 by
          rwa [e₁, e₂]))).symm
      _ = g' q := by rw [← e]
  set F : SurfaceAmbient → SurfaceAmbient := fun q => if q ∈ L then f q else g q
  set G : SurfaceAmbient → SurfaceAmbient := fun q => if q ∈ L then f' q else g' q
  have hFR : ∀ q ∈ U.toSubmanifold.carrier, q ∈ Rt → F q = g q := fun q hq h => by
    by_cases h' : q ∈ L
    · simp only [F, h', if_true]
      exact hband q hq h h'
    · simp [F, h']
  have hGR : ∀ q ∈ U'.toSubmanifold.carrier, q ∈ Rt → G q = g' q := fun q hq h => by
    by_cases h' : q ∈ L
    · simp only [G, h', if_true]
      exact hband' q hq h h'
    · simp [G, h']
  have hL : IsOpen L := isOpen_leftOfCurve (hc.add continuous_const)
  have hR : IsOpen Rt := isOpen_rightOfCurve (hc.sub continuous_const)
  have hF : IsSignedMap F U.toSubmanifold U'.toSubmanifold :=
    IsSignedMap.piecewise hL hR (fun q _ => hcov q) hA hB hA' hB' hf hg
      (fun q hq => keepL hf.1 hff kf' q (mL q hq.1 hq.2) hq.2)
      (fun q hq => keepR hg.1 hgg kg' q (mR q hq.1 hq.2) hq.2)
      fun q hq => hband q hq.1 hq.2.2 hq.2.1
  have hG : IsSignedMap G U'.toSubmanifold U.toSubmanifold :=
    IsSignedMap.piecewise hL hR (fun q _ => hcov q) hA' hB' hA hB hf' hg'
      (fun q hq => keepL hf'.1 hff' kf q (mL' q hq.1 hq.2) hq.2)
      (fun q hq => keepR hg'.1 hgg' kg q (mR' q hq.1 hq.2) hq.2)
      fun q hq => hband' q hq.1 hq.2.2 hq.2.1
  have hGF : LeftInvOn G F U.toSubmanifold.carrier := fun q hq => by
    by_cases h : q ∈ L
    · simp only [F, G, h, keepL hf.1 hff kf' q (mL q hq h) h, if_true]
      exact hff (mL q hq h)
    · have h' := (hcov q).resolve_left h
      have hm := hF.1 hq
      rw [hFR q hq h'] at hm ⊢
      rw [hGR _ hm (keepR hg.1 hgg kg' q (mR q hq h') h'), hgg (mR q hq h')]
  have hFG : LeftInvOn F G U'.toSubmanifold.carrier := fun q hq => by
    by_cases h : q ∈ L
    · simp only [F, G, h, keepL hf'.1 hff' kf q (mL' q hq h) h, if_true]
      exact hff' (mL' q hq h)
    · have h' := (hcov q).resolve_left h
      have hm := hG.1 hq
      rw [hGR q hq h'] at hm ⊢
      rw [hFR _ hm (keepR hg'.1 hgg' kg q (mR' q hq h') h'), hgg' (mR' q hq h')]
  have e₁ : EqOn F (Prod.map id α.toFun)
      (U.toSubmanifold.carrier ∩ {q | q.1 < -R ∨ R < |q.2.1|}) := fun q ⟨hq, hqR⟩ => by
    rcases le_or_gt q.2.1 (c q.1) with h | h
    · simp only [F, show q ∈ L from show q.2.1 < c q.1 + η by linarith, if_true]
      exact (hbot q hq hqR).1 h
    · rw [hFR q hq (show c q.1 - η < q.2.1 by linarith)]
      exact (hbot q hq hqR).2 h
  have e₂ : EqOn F (Prod.map id β.toFun)
      (U.toSubmanifold.carrier ∩ {q | R < q.1 ∨ R < |q.2.1|}) := fun q ⟨hq, hqR⟩ => by
    rcases le_or_gt q.2.1 (c q.1) with h | h
    · simp only [F, show q ∈ L from show q.2.1 < c q.1 + η by linarith, if_true]
      exact (htop q hq hqR).1 h
    · rw [hFR q hq (show c q.1 - η < q.2.1 by linarith)]
      exact (htop q hq hqR).2 h
  obtain ⟨R', -, e₃, e₄⟩ := exists_exact_inverse (T := U') hGF e₁ e₂
  exact ⟨F, G, hF, hG, hGF, hFG, hasBoundary_of_exact e₁ e₂,
    hasBoundary_of_exact (α := α.symm) (β := β.symm) e₃ e₄⟩

end TwoBordism

end Canon
