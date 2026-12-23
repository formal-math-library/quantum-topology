import Canon.TangleGeneral.Higher.Proofs.Cover.Shear.Existence
import Canon.TangleGeneral.Higher.Proofs.Cover.Shear.Isolated

/-!
# A shift at one parameter of a family

Let the members of a family meet a class within some step of the filtration.  The points with
data outside an earlier step lie between the intervals, so near a parameter they are near those at
the parameter.  As these are finitely many, one shift off the intervals has given differentials at
them, and what holds at them and near them holds at the new points of all nearby members.

## Main results

* `TangleGeneral.Higher.eventually_forall_isNewPointIn`: **new points of nearby members.**
* `TangleGeneral.Higher.exists_shift_at`: **a shift at a parameter.**
-/

open Set Filter Canon.Bordism HigherBord
open TangleGeneral.Generation (IsHorizontalIn)
open TangleGeneral.Continuous
open scoped ContDiff Topology

attribute [local instance] RealGrassmannian.topology

noncomputable section

namespace TangleGeneral.Higher

variable {k n : ℕ} {K : Fin (k + (n + 1)) → ℕ} {X : Type} [TopologicalSpace X]
  {π : C(X, Plane k (n + 1))} {G : MarkCondition k (n + 1) (Mark k n)} {i : ℕ}
  {P : Type} [TopologicalSpace P] {v : P → TangMember (markProj π (Mark k n)) K}

/-- The new points of a member lie strictly between its outer intervals and off all intervals. -/
theorem notMem_Icc_of_isNewPointIn
    (hG : ∀ {U : Set (Canon.Bordism.Ambient (k + (n + 1)))} {e w},
      G.Good U e w → (filtrationCondition k n i).Good U e w)
    (hv : IsMarkedFamily G v) {j : ℕ} {s : P} {e : Canon.Bordism.Ambient (k + (n + 1))}
    (he : IsNewPointIn (filtrationCondition k n j) (v s) e) (a : Fin (k + (n + 1))) :
    e.2 a ∈ Ioo ((v s).base.hi a 0) ((v s).base.lo a (Fin.last _)) ∧
      ∀ b, e.2 a ∉ Icc ((v s).base.lo a b) ((v s).base.hi a b) := by
  have hv' : IsMemberFamily (n + 1) fun s ↦ (v s).base := hv.isTangFamily.isMemberFamily
  have h0 : ∀ s, ∀ e ∈ (v s).base.part 0, e.1 = 0 := fun s e he ↦
    hv.isTangFamily.fst_eq_zero s e (mem_iUnion.2 ⟨0, he⟩)
  have hpart : (v s).base.union = (v s).base.part 0 :=
    iUnion_eq_const fun β : Fin 1 ↦ by rw [Subsingleton.elim β 0]
  obtain ⟨z, hz, hbad⟩ := he
  have hmem : e ∈ (v s).base.part 0 := hpart ▸ hv.isTangFamily.mem_union hz
  have hd := hG (hv.good s e z hz)
  rw [hpart] at hd hbad
  obtain ⟨⟨-, hns⟩, -⟩ :=
    isHorizontalIn_and_eventually_eq_of_not_hasFrameData hv' h0 hmem hd hbad
  obtain ⟨F, hF⟩ := hv'
  obtain ⟨M, hM⟩ := F.isFamily 0
  have hbase : (v s).base = F.member s := (congrFun hF s).symm
  rw [hbase] at hmem hns ⊢
  have hbox := hM.mem_box _ hmem a
  have hno : ∀ b, e.2 a ∉ Icc (F.grid.lo a b s) (F.grid.hi a b s) := fun b hb ↦ hns fun u ↦ by
    obtain ⟨w, hw, hwu⟩ := hM.submersive _ hmem a b hb u
    exact ⟨w, hw, fun b' hb' ↦ hwu b' ((Fin.le_last a).trans hb')⟩
  exact ⟨⟨lt_of_not_ge fun h ↦ hno 0 ⟨hbox.1.le, h⟩,
    lt_of_not_ge fun h ↦ hno _ ⟨h, hbox.2.le⟩⟩, hno⟩

/-- **The new points of nearby members are near those of a member**: what holds at the new points
of a member and near them holds at the new points of all nearby members. -/
theorem eventually_forall_isNewPointIn
    (hG : ∀ {U : Set (Canon.Bordism.Ambient (k + (n + 1)))} {e w},
      G.Good U e w → (filtrationCondition k n i).Good U e w)
    (hv : IsMarkedFamily G v) (j : ℕ) (s₀ : P)
    {Φ : Canon.Bordism.Ambient (k + (n + 1)) × P → Prop}
    (hΦ : ∀ e, IsNewPointIn (filtrationCondition k n j) (v s₀) e →
      ∀ᶠ p in 𝓝 (e, s₀), p.1 ∈ (v p.2).base.union → Φ p) :
    ∀ᶠ s in 𝓝 s₀, ∀ e, IsNewPointIn (filtrationCondition k n j) (v s) e → Φ (e, s) := by
  obtain ⟨F, hF⟩ := hv.isTangFamily.isMemberFamily
  obtain ⟨M, hM⟩ := F.isFamily 0
  have hbase : ∀ s, (v s).base = F.member s := fun s ↦ (congrFun hF s).symm
  have hunion : ∀ {s e}, e ∈ (v s).base.union ↔ (e, s) ∈ F.part 0 := fun {s e} ↦ by
    rw [show (v s).base.union = (v s).base.part 0 from
      iUnion_eq_const fun β : Fin 1 ↦ by rw [Subsingleton.elim β 0], hbase s]
    exact Iff.rfl
  let B : Set (Fin (k + (n + 1)) → ℝ) := Set.univ.pi fun a ↦
    Icc (F.grid.hi a 0 s₀ - 1) (F.grid.lo a (Fin.last _) s₀ + 1)
  have hloc : ∀ y ∈ B, ∀ᶠ q in 𝓝 (s₀, y),
      IsNewPointIn (filtrationCondition k n j) (v q.1) ((0 : ℕ → ℝ), q.2) →
        Φ (((0 : ℕ → ℝ), q.2), q.1) := fun y _ ↦ by
    let σ : P × (Fin (k + (n + 1)) → ℝ) → Canon.Bordism.Ambient (k + (n + 1)) × P :=
      fun q ↦ (((0 : ℕ → ℝ), q.2), q.1)
    have hσ : Continuous σ :=
      (continuous_const.prodMk continuous_snd).prodMk continuous_fst
    have hmem : ∀ {q : P × (Fin (k + (n + 1)) → ℝ)},
        IsNewPointIn (filtrationCondition k n j) (v q.1) ((0 : ℕ → ℝ), q.2) →
          ((0 : ℕ → ℝ), q.2) ∈ (v q.1).base.union := fun h ↦
      hv.isTangFamily.mem_union h.choose_spec.1
    by_cases hm : ((0 : ℕ → ℝ), y) ∈ (v s₀).base.union
    · by_cases hnew : IsNewPointIn (filtrationCondition k n j) (v s₀) ((0 : ℕ → ℝ), y)
      · exact (hσ.continuousAt.eventually (hΦ _ hnew)).mono fun q hq h ↦ hq (hmem h)
      · exact (hσ.continuousAt.eventually (eventually_not_isNewPointIn
          (isOpenCondition_filtrationCondition k n j) hv.isTangFamily hm hnew)).mono
            fun q hq h ↦ absurd h (hq (hmem h))
    -- a time which is not in the member
    by_cases hy : ∀ a, y a ∈ Ioo (F.grid.lo a 0 s₀) (F.grid.hi a (Fin.last _) s₀)
    · have hout : σ (s₀, y) ∉ closure (F.part 0) := fun h ↦ hm (hunion.2 (hM.isClosed _ h hy))
      exact (hσ.continuousAt.eventually (isClosed_closure.isOpen_compl.mem_nhds hout)).mono
        fun q hq h ↦ absurd (subset_closure (hunion.1 (hmem h))) hq
    · obtain ⟨a, ha⟩ := not_forall.1 hy
      have hlt : y a < F.grid.hi a 0 s₀ ∨ F.grid.lo a (Fin.last _) s₀ < y a := by
        rcases not_and_or.1 ha with h | h
        · exact Or.inl ((not_lt.1 h).trans_lt (F.grid.lo_lt_hi a 0 s₀))
        · exact Or.inr ((F.grid.lo_lt_hi a _ s₀).trans_le (not_lt.1 h))
      have hya : Continuous fun q : P × (Fin (k + (n + 1)) → ℝ) ↦ q.2 a :=
        (continuous_apply a).comp continuous_snd
      have hev : ∀ᶠ q in 𝓝 (s₀, y),
          q.2 a < F.grid.hi a 0 q.1 ∨ F.grid.lo a (Fin.last _) q.1 < q.2 a :=
        ((isOpen_lt hya ((F.grid.hi a 0).continuous.comp continuous_fst)).union
          (isOpen_lt ((F.grid.lo a (Fin.last _)).continuous.comp continuous_fst) hya)).mem_nhds hlt
      refine hev.mono fun q hq h ↦ absurd hq ?_
      obtain ⟨h₁, h₂⟩ := (notMem_Icc_of_isNewPointIn hG hv h a).1
      rw [hbase] at h₁ h₂
      change F.grid.hi a 0 q.1 < q.2 a at h₁
      change q.2 a < F.grid.lo a (Fin.last _) q.1 at h₂
      exact not_or.2 ⟨h₁.not_gt, h₂.not_gt⟩
  have hB : ∀ᶠ s in 𝓝 s₀, ∀ a,
      F.grid.hi a 0 s₀ - 1 < F.grid.hi a 0 s ∧
        F.grid.lo a (Fin.last _) s < F.grid.lo a (Fin.last _) s₀ + 1 :=
    eventually_all.2 fun a ↦ ((F.grid.hi a 0).continuous.continuousAt.eventually
      (lt_mem_nhds (sub_one_lt _))).and
        ((F.grid.lo a (Fin.last _)).continuous.continuousAt.eventually
          (gt_mem_nhds (lt_add_one _)))
  filter_upwards [(isCompact_univ_pi fun a ↦ isCompact_Icc
    (a := F.grid.hi a 0 s₀ - 1) (b := F.grid.lo a (Fin.last _) s₀ + 1))
      |>.eventually_forall_of_forall_eventually (P := fun s y ↦
        IsNewPointIn (filtrationCondition k n j) (v s) ((0 : ℕ → ℝ), y) →
          Φ (((0 : ℕ → ℝ), y), s)) hloc, hB] with s hs hsB e he
  have he' := hv.isTangFamily.fst_eq_zero s e (hv.isTangFamily.mem_union he.choose_spec.1)
  have hee : ((0 : ℕ → ℝ), e.2) = e := Prod.ext he'.symm rfl
  have h := hs e.2 (fun a _ ↦ ?_)
  · rw [hee] at h
    exact h he
  · obtain ⟨h₁, h₂⟩ := (notMem_Icc_of_isNewPointIn hG hv he a).1
    rw [hbase] at h₁ h₂
    exact ⟨((hsB a).1.trans h₁).le, (h₂.trans (hsB a).2).le⟩

/-- **A shift at a parameter**: smooth, with compact support off the intervals of all nearby
members, of derivative above minus one along its axis and with given differentials at the new
points of the member. -/
theorem exists_shift_at
    (hG : ∀ {U : Set (Canon.Bordism.Ambient (k + (n + 1)))} {e w},
      G.Good U e w → (filtrationCondition k n i).Good U e w)
    (hv : IsMarkedFamily G v) (j : ℕ) (s₀ : P) {a b : Fin (k + (n + 1))} (hab : a ≠ b)
    (γ : Canon.Bordism.Ambient (k + (n + 1)) → ℝ) :
    ∃ W : (Fin (k + (n + 1)) → ℝ) → ℝ, ContDiff ℝ ∞ W ∧ HasCompactSupport W ∧
      (∀ y, -1 < fderiv ℝ W y (Pi.single a 1)) ∧
      (∀ᶠ s in 𝓝 s₀, ∀ y ∈ tsupport W, ∀ c d,
        y c ∉ Icc ((v s).base.lo c d) ((v s).base.hi c d)) ∧
      ∀ e, IsNewPointIn (filtrationCondition k n j) (v s₀) e →
        W e.2 = 0 ∧ fderiv ℝ W e.2 =
          γ e • (ContinuousLinearMap.proj b : (Fin (k + (n + 1)) → ℝ) →L[ℝ] ℝ) := by
  obtain ⟨F, hF⟩ := hv.isTangFamily.isMemberFamily
  have hlo : ∀ s c d, (v s).base.lo c d = F.grid.lo c d s := fun s c d ↦
    congrFun (congrFun (congrArg FamilyMember.lo (congrFun hF s).symm) c) d
  have hhi : ∀ s c d, (v s).base.hi c d = F.grid.hi c d s := fun s c d ↦
    congrFun (congrFun (congrArg FamilyMember.hi (congrFun hF s).symm) c) d
  let T : Set (P × (Fin (k + (n + 1)) → ℝ)) :=
    {q | ∀ c d, q.2 c ∉ Icc ((v q.1).base.lo c d) ((v q.1).base.hi c d)}
  have hT : IsOpen T := by
    simp only [T, hlo, hhi, Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun c ↦ isOpen_iInter_of_finite fun d ↦
      ((isClosed_le ((F.grid.lo c d).continuous.comp continuous_fst)
        ((continuous_apply c).comp continuous_snd)).inter
        (isClosed_le ((continuous_apply c).comp continuous_snd)
          ((F.grid.hi c d).continuous.comp continuous_fst))).isOpen_compl
  let O : Set (Fin (k + (n + 1)) → ℝ) := {y | (s₀, y) ∈ T}
  have hN := finite_setOf_isNewPointIn hG hv j s₀
  obtain ⟨W, hW, hWc, hWO, hWa, hWd⟩ := exists_shift_eq_smul_proj (O := O)
    (hT.preimage (continuous_const.prodMk continuous_id)) (F := (hN.image Prod.snd).toFinset)
    (fun y hy ↦ by
      obtain ⟨e, he, rfl⟩ := (Set.Finite.mem_toFinset _).1 hy
      exact fun c ↦ (notMem_Icc_of_isNewPointIn hG hv he c).2) hab
    fun y ↦ γ ((0 : ℕ → ℝ), y)
  refine ⟨W, hW, hWc, hWa, ?_, fun e he ↦ ?_⟩
  · exact hWc.isCompact.eventually_forall_of_forall_eventually fun y hy ↦
      hT.mem_nhds (show (s₀, y) ∈ T from hWO hy)
  · have hee : ((0 : ℕ → ℝ), e.2) = e :=
      Prod.ext (hv.isTangFamily.fst_eq_zero s₀ e
        (hv.isTangFamily.mem_union he.choose_spec.1)).symm rfl
    have h := hWd e.2 ((Set.Finite.mem_toFinset _).2 ⟨e, he, rfl⟩)
    rwa [hee] at h

end TangleGeneral.Higher
