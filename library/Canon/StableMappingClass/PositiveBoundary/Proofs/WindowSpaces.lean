import Canon.CobordismProgram.Stabilisation.Proofs.LoopClass
import Canon.StableMappingClass.PositiveBoundary.Proofs.ChainsAbove
import Canon.StableMappingClass.PositiveBoundary.Proofs.PositiveCuts

/-!
# Long manifolds with positive windows

A window of a long manifold is an open set of levels, varying openly along families.  It is
positive when it is not empty and each of its levels reaches the higher ones.  Chains of regular
levels in a positive window compare the long manifolds with positive windows and those with
positive chains of cuts: forgetting the window is a homotopy equivalence in each degree, its
inverse taking the levels joined to a cut by regular levels, and the chains exist near each
parameter.

## Main definitions

* `StableMappingClass.PositiveBoundary.windowedClass D d`,
  `StableMappingClass.PositiveBoundary.positiveWindowClass D d`
* `StableMappingClass.PositiveBoundary.windowCuts D d`

## Main results

* `StableMappingClass.PositiveBoundary.isWeakEquivalence_forgetWindow`
* `StableMappingClass.PositiveBoundary.isWeakEquivalence_forgetWindowCuts`
* `StableMappingClass.PositiveBoundary.isWeakEquivalence_diag_windowToPositiveCuts`
-/

open CategoryTheory MonoidalCategory Opposite Set Filter HigherBord CobordismProgram
  CobordismProgram.Submanifolds CobordismProgram.CutsResolution CobordismProgram.Bisimplicial
open Canon (TopologicalSimplex)
open scoped Topology

noncomputable section

namespace StableMappingClass.PositiveBoundary

section Path

variable {M : Type} {F : FamilyClass M} {N : Type} {G : FamilyClass N}

/-- **A path of operations on members** between two maps of spaces of families makes them
homotopic. -/
theorem homotopyClass_mk_eq_of_path (f : unitInterval → M → N)
    (hf : ∀ {P : Type} [TopologicalSpace P] (v : P → M), F.IsMember v →
      G.IsMember fun z : P × unitInterval => f z.2 (v z.1))
    (g₀ g₁ : F.space ⟶ G.space) (h₀ : ∀ L x, (g₀.app L x).1 = fun s => f 0 (x.1 s))
    (h₁ : ∀ L x, (g₁.app L x).1 = fun s => f 1 (x.1 s)) :
    HigherCat.HomotopyClass.mk g₀ = HigherCat.HomotopyClass.mk g₁ := by
  have hend : ∀ (t : unitInterval) {P : Type} [TopologicalSpace P] (v : P → M), F.IsMember v →
      G.IsMember (f t ∘ v) := fun t _ _ v hv =>
    G.comp (hf v hv) ((ContinuousMap.id _).prodMk (ContinuousMap.const _ t))
  rw [show g₀ = F.pushHom G (f 0) (hend 0) by ext L x; exact Subtype.ext (h₀ L x),
    show g₁ = F.pushHom G (f 1) (hend 1) by ext L x; exact Subtype.ext (h₁ L x)]
  exact FamilyClass.mk_pushHom_eq_of_homotopy (hend 0) (hend 1) (fun m t => f t m) hf
    (fun _ _ _ => rfl) fun _ _ _ => rfl

end Path

variable {r d p : ℕ} {D : FieldKind (EuclideanSpace ℝ (Fin (r + 1)))} {P : Type}
  [TopologicalSpace P]

/-- On segments of regular levels reaching one pair is reaching every pair. -/
theorem IsProperFamily.reaches_of_regular {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {S : Set (E × P)} {τ : E →L[ℝ] ℝ} (h : IsProperFamily d S τ) {s : P}
    {A B : Set ℝ} (hA : _root_.IsPreconnected A) (hB : _root_.IsPreconnected B)
    (hA' : ∀ c ∈ A, IsRegularHeight S τ s c) (hB' : ∀ c ∈ B, IsRegularHeight S τ s c)
    {a a' b b' : ℝ} (ha : a ∈ A) (ha' : a' ∈ A) (hb : b ∈ B) (hb' : b' ∈ B) (hab : a ≤ b)
    (hr : a' ≤ b' → Reaches (member S s) τ a' b') : Reaches (member S s) τ a b := by
  have : PreconnectedSpace (A ×ˢ B : Set (ℝ × ℝ)) :=
    isPreconnected_iff_preconnectedSpace.1 (hA.prod hB)
  let T : Set (A ×ˢ B : Set (ℝ × ℝ)) := {q | q.1.1 ≤ q.1.2 → Reaches (member S s) τ q.1.1 q.1.2}
  have hc : Continuous fun q : (A ×ˢ B : Set (ℝ × ℝ)) => (s, q.1.1, q.1.2) :=
    continuous_const.prodMk continuous_subtype_val
  have hT : IsClopen T := by
    refine ⟨isOpen_compl_iff.1 (isOpen_iff_eventually.2 fun q hq => ?_),
      isOpen_iff_eventually.2 fun q hq => ?_⟩
    · obtain ⟨hle, hno⟩ := Classical.not_imp.1 hq
      have hne : q.1.1 < q.1.2 := hle.lt_of_ne fun e => hno (Reaches.of_le e.ge)
      filter_upwards [hc.continuousAt.eventually (h.eventually_not_reaches (hA' _ q.2.1) hno),
        ((continuous_fst.comp continuous_subtype_val).continuousAt (x := q)).eventually_lt
          (continuous_snd.comp continuous_subtype_val).continuousAt hne] with q' hq' hlt hq''
      exact hq' (hq'' (le_of_lt hlt))
    · rcases le_or_gt q.1.1 q.1.2 with hle | hlt
      · filter_upwards [hc.continuousAt.eventually
          (h.eventually_reaches (hA' _ q.2.1) (hB' _ q.2.2) hle (hq hle))] with q' hq'
        exact fun _ => hq'
      · filter_upwards [((continuous_snd.comp continuous_subtype_val).continuousAt
          (x := q)).eventually_lt (continuous_fst.comp continuous_subtype_val).continuousAt hlt]
          with q' hq'
        exact fun hle => absurd hle (not_le.2 hq')
  rcases isClopen_iff.1 hT with e | e
  · exact absurd hr (fun hr' => (e.subset (show (⟨(a', b'), ha', hb'⟩ : (A ×ˢ B : Set _)) ∈ T
      from hr')).elim)
  · exact (e.superset (mem_univ (⟨(a, b), ha, hb⟩ : (A ×ˢ B : Set _))) :) hab

/-- The long manifolds with windows varying openly. -/
def windowClass (D : FieldKind (EuclideanSpace ℝ (Fin (r + 1)))) (d : ℕ) :
    FamilyClass (Set ℝ × Member D) where
  IsMember {P _} v := (confinedClass D d 1).IsMember (fun s => (v s).2) ∧
    IsOpen {x : P × ℝ | x.2 ∈ (v x.1).1}
  comp hv φ := ⟨(confinedClass D d 1).comp hv.1 φ,
    hv.2.preimage (φ.continuous.prodMap continuous_id)⟩
  glue {P ι _ _ v} C hC hcov hv := by
    refine ⟨(confinedClass D d 1).glue C hC hcov fun k => (hv k).1, ?_⟩
    rw [← isClosed_compl_iff]
    have e : {x : P × ℝ | x.2 ∈ (v x.1).1}ᶜ =
        ⋃ k, Prod.map (Subtype.val : C k → P) id '' {x | x.2 ∈ (v x.1).1}ᶜ := by
      ext ⟨s, b⟩
      simp only [mem_compl_iff, mem_ofPred_eq, mem_iUnion, mem_image]
      refine ⟨fun h => (hcov s).imp fun k hk => ⟨(⟨s, hk⟩, b), h, rfl⟩, ?_⟩
      rintro ⟨k, ⟨x, c⟩, hx, h⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      exact hx
    rw [e]
    exact isClosed_iUnion_of_finite fun k =>
      (((hC k).isClosedEmbedding_subtypeVal).prodMap .id).isClosedMap _ (hv k).2.isClosed_compl

/-- A window is positive when it is not empty and each level in it reaches the higher ones. -/
abbrev IsPositiveWindow (x : Set ℝ × Member D) : Prop :=
  x.1.Nonempty ∧ ∀ a ∈ x.1, ∀ b ∈ x.1, a ≤ b → Reaches (carrier x.2) (height r) a b

/-- The long manifolds with non-empty windows. -/
abbrev windowedClass (D : FieldKind (EuclideanSpace ℝ (Fin (r + 1)))) (d : ℕ) :
    FamilyClass (Set ℝ × Member D) :=
  (windowClass D d).sub fun x => x.1.Nonempty

/-- The long manifolds with positive windows. -/
abbrev positiveWindowClass (D : FieldKind (EuclideanSpace ℝ (Fin (r + 1)))) (d : ℕ) :
    FamilyClass (Set ℝ × Member D) :=
  (windowClass D d).sub IsPositiveWindow

/-- Positive windows among the non-empty ones. -/
def positiveWindowIncl (D : FieldKind (EuclideanSpace ℝ (Fin (r + 1)))) (d : ℕ) :
    (positiveWindowClass D d).space ⟶ (windowedClass D d).space :=
  FamilyClass.inclHom fun _ hv => ⟨hv.1, fun s => (hv.2 s).1⟩

/-- Forgetting the windows. -/
def forgetWindow (D : FieldKind (EuclideanSpace ℝ (Fin (r + 1)))) (d : ℕ) :
    (windowedClass D d).space ⟶ confinedSpace D d 1 :=
  (windowedClass D d).pushHom (confinedClass D d 1) Prod.snd fun _ hv => hv.1.1

/-- **Forgetting non-empty windows is a weak equivalence**: any window grows to all levels. -/
theorem isWeakEquivalence_forgetWindow :
    HigherCat.IsWeakEquivalence (forgetWindow D d) := by
  let g : confinedSpace D d 1 ⟶ (windowedClass D d).space :=
    (confinedClass D d 1).pushHom (windowedClass D d) (fun μ => (univ, μ))
      fun _ hv => ⟨⟨hv, isOpen_univ⟩, fun _ => univ_nonempty⟩
  refine HigherCat.isWeakEquivalence_of_homotopyInverse _ g ?_ rfl
  refine (homotopyClass_mk_eq_of_path (F := windowedClass D d) (G := windowedClass D d)
    (fun t x => ({b | b ∈ x.1 ∨ 0 < t}, x.2)) (fun {P} _ v hv => ?_) _ _ (fun L x => ?_)
    fun L x => ?_).symm
  · refine ⟨⟨(confinedClass D d 1).comp hv.1.1 ⟨Prod.fst, continuous_fst⟩, ?_⟩,
      fun z => (hv.2 z.1).imp fun _ hb => Or.inl hb⟩
    exact (hv.1.2.preimage ((continuous_fst.comp continuous_fst).prodMk continuous_snd)).union
      (isOpen_lt continuous_const
        (continuous_subtype_val.comp (continuous_snd.comp continuous_fst)))
  · funext s
    exact Prod.ext (by ext b; simp) rfl
  · funext s
    exact Prod.ext (Set.ext fun b => iff_of_true trivial (Or.inr zero_lt_one)) rfl

/-- A regular level in the window. -/
abbrev IsWindowLevel (b : ℝ) (x : Set ℝ × Member D) : Prop :=
  b ∈ x.1 ∧ HasRegularLevel b x.2

/-- The long manifolds with positive windows and chains of regular cuts in them. -/
abbrev windowCuts (D : FieldKind (EuclideanSpace ℝ (Fin (r + 1)))) (d : ℕ) :
    SimplexCategoryᵒᵖ ⥤ SSet.{0} :=
  cutsSpaces (positiveWindowClass D d) IsWindowLevel

/-- The pairs of a parameter and a regular level form an open set. -/
theorem isOpen_setOf_hasRegularLevel {v : P → Member D}
    (hv : (confinedClass D d 1).IsMember v) :
    IsOpen {x : P × ℝ | HasRegularLevel x.2 (v x.1)} := by
  simp only [hasRegularLevel_iff]
  exact isOpen_setOf_isRegularHeight hv.1.isSubmanifold (isProperFamily_of_confined hv).isProperMap

/-- **Positive windows have chains of cuts** near each parameter. -/
theorem isWeakEquivalence_forgetWindowCuts :
    HigherCat.IsWeakEquivalence
      (forgetCuts (positiveWindowClass D d) (IsWindowLevel (D := D))) := by
  have key : ∀ {n : ℕ} (v : (positiveWindowClass D d).space.obj (op (SimplexCategory.mk n)))
      (z : TopologicalSimplex n)
      (lo : ℝ), lo ∈ (v.1 z).1 → ∃ b, lo < b ∧ ∀ᶠ s in 𝓝 z, IsWindowLevel b (v.1 s) := by
    intro n v z lo hlo
    have hsec : IsOpen {b : ℝ | b ∈ (v.1 z).1} := v.2.1.2.preimage (Continuous.prodMk_right z)
    obtain ⟨ε, hε, hsub⟩ := Metric.isOpen_iff.1 hsec lo hlo
    obtain ⟨b, hb, hreg⟩ := exists_isRegularHeight_mem (τ := height r) v.2.1.1.1.isSubmanifold z
      (show lo < lo + ε by linarith)
    refine ⟨b, hb.1, Filter.Eventually.and ?_ ?_⟩
    · exact (v.2.1.2.preimage (Continuous.prodMk_left b)).mem_nhds (hsub (by
        rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.2 hb.1)]; linarith [hb.2]))
    · exact ((isOpen_setOf_hasRegularLevel v.2.1.1).preimage (Continuous.prodMk_left b)).mem_nhds
        ((hasRegularLevel_iff (fun s => (v.1 s).2) z b).2 hreg)
  refine (HigherCat.Bridge.isWeakEquivalence_iff _).1
    (isWeakEquivalence_forgetCuts_of_eventually _ _ (fun v z => ?_)
      fun v z lo hlo => key v z lo hlo.1)
  obtain ⟨b₀, hb₀⟩ := (v.2.2 z).1
  exact (key v z b₀ hb₀).imp fun _ hb => hb.2

/-- The levels joined to one of the cuts by regular levels. -/
def canWindow (a : Fin (p + 1) → ℝ) (μ : Member D) : Set ℝ :=
  {b | ∃ i, ∀ c ∈ uIcc b (a i), HasRegularLevel c μ}

/-- The cuts are in their canonical window. -/
theorem mem_canWindow {a : Fin (p + 1) → ℝ} {μ : Member D} {i : Fin (p + 1)}
    (h : HasRegularLevel (a i) μ) : a i ∈ canWindow a μ :=
  ⟨i, fun c hc => by rw [uIcc_self, mem_singleton_iff] at hc; exact hc ▸ h⟩

/-- The canonical windows of a family are open. -/
theorem isOpen_canWindow {v : P → (Fin (p + 1) → ℝ) × Member D}
    (hc : Continuous fun s => (v s).1) (hv : (confinedClass D d 1).IsMember fun s => (v s).2) :
    IsOpen {x : P × ℝ | x.2 ∈ canWindow (v x.1).1 (v x.1).2} := by
  rw [show {x : P × ℝ | x.2 ∈ canWindow (v x.1).1 (v x.1).2} =
      ⋃ i, {x : P × ℝ | ∀ c ∈ uIcc x.2 ((v x.1).1 i), HasRegularLevel c (v x.1).2} by
    ext x; simp only [mem_iUnion]; exact Iff.rfl]
  refine isOpen_iUnion fun i => isOpen_iff_eventually.2 fun x hx => ?_
  have hm : Continuous fun w : (P × ℝ) × ℝ =>
      (w.1.1, (1 - w.2) • w.1.2 + w.2 • (v w.1.1).1 i) :=
    continuous_fst.fst.prodMk (((continuous_const.sub continuous_snd).smul continuous_fst.snd).add
      (continuous_snd.smul ((continuous_apply i).comp (hc.comp continuous_fst.fst))))
  have h : ∀ t ∈ Icc (0 : ℝ) 1, ∀ᶠ w : (P × ℝ) × ℝ in 𝓝 (x, t),
      HasRegularLevel ((1 - w.2) • w.1.2 + w.2 • (v w.1.1).1 i) (v w.1.1).2 := fun t ht => by
    have hmem : (1 - t) • x.2 + t • (v x.1).1 i ∈ uIcc x.2 ((v x.1).1 i) := by
      rw [← segment_eq_uIcc, segment_eq_image]
      exact mem_image_of_mem (fun t : ℝ => (1 - t) • x.2 + t • (v x.1).1 i) ht
    exact hm.continuousAt.eventually
      (p := fun u : P × ℝ => HasRegularLevel u.2 (v u.1).2)
      ((isOpen_setOf_hasRegularLevel hv).mem_nhds
        (x := (x.1, (1 - t) • x.2 + t • (v x.1).1 i)) (hx _ hmem))
  refine ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).eventually_forall_of_forall_eventually
    (P := fun y t => HasRegularLevel ((1 - t) • y.2 + t • (v y.1).1 i) (v y.1).2) h).mono
        fun y hy c hc' => ?_
  rw [← segment_eq_uIcc, segment_eq_image] at hc'
  obtain ⟨t, ht, rfl⟩ := hc'
  exact hy t ht

/-- Forgetting the windows, in each degree. -/
def windowToPositiveCuts (D : FieldKind (EuclideanSpace ℝ (Fin (r + 1)))) (d : ℕ) :
    windowCuts D d ⟶ (positiveCuts D d).toSpace where
  app _ :=
    { app := fun _ => ↾fun v => ⟨⟨fun s => ((v.1 s).1, (v.1 s).2.2), v.2.1, v.2.2.1,
          fun s => ⟨(v.2.2.2.1 s).1, fun i => ((v.2.2.2.1 s).2 i).2⟩, v.2.2.2.2.1.1⟩,
        fun s _ _ hij => (v.2.2.2.2.2 s).2 _ ((v.2.2.2.1 s).2 _).1 _ ((v.2.2.2.1 s).2 _).1
          ((v.2.2.2.1 s).1 hij)⟩
      naturality := fun _ _ _ => rfl }
  naturality _ _ _ := rfl

/-- A family with positive chains of cuts is one with cuts in their canonical positive windows. -/
theorem isMember_canWindow {v : P → (Fin (p + 1) → ℝ) × Member D}
    (hv : (cutsClass (confinedClass D d 1) HasRegularLevel p).IsMember v)
    (hpos : ∀ s, IsPositiveCuts (v s).1 (v s).2) :
    (cutsClass (positiveWindowClass D d) IsWindowLevel p).IsMember
      fun s => ((v s).1, (canWindow (v s).1 (v s).2, (v s).2)) := by
  refine ⟨hv.1, hv.2.1, fun s => ⟨(hv.2.2.1 s).1, fun i =>
    ⟨mem_canWindow ((hv.2.2.1 s).2 i), (hv.2.2.1 s).2 i⟩⟩,
    ⟨hv.2.2.2, isOpen_canWindow hv.1 hv.2.2.2⟩, fun s =>
      ⟨⟨_, mem_canWindow ((hv.2.2.1 s).2 0)⟩, ?_⟩⟩
  rintro a ⟨i, hi⟩ b ⟨j, hj⟩ hab
  refine (isProperFamily_of_confined hv.2.2.2).reaches_of_regular (s := s)
    (isPreconnected_uIcc) (isPreconnected_uIcc)
    (fun c hc => (hasRegularLevel_iff (fun s => (v s).2) s c).1 (hi c hc))
    (fun c hc => (hasRegularLevel_iff (fun s => (v s).2) s c).1 (hj c hc))
    left_mem_uIcc right_mem_uIcc left_mem_uIcc right_mem_uIcc hab fun hle => ?_
  rcases le_total i j with hij | hji
  · exact hpos s i j hij
  · exact Reaches.of_le ((hv.2.2.1 s).1 hji)

/-- The levels of a window which are in the canonical window of the cuts. -/
def commonWindow (x : (Fin (p + 1) → ℝ) × (Set ℝ × Member D)) : Set ℝ :=
  x.2.1 ∩ canWindow x.1 x.2.2

/-- A window containing the common one grows from it in a path of families with cuts in positive
windows. -/
theorem isMember_windowPath (T : (Fin (p + 1) → ℝ) × (Set ℝ × Member D) → Set ℝ)
    (hsub : ∀ x, commonWindow x ⊆ T x)
    (hT : ∀ {P : Type} [TopologicalSpace P] (v : P → _),
      (cutsClass (positiveWindowClass D d) IsWindowLevel p).IsMember v →
        (windowClass D d).IsMember (fun s => (T (v s), (v s).2.2)) ∧
          ∀ s, IsPositiveWindow (T (v s), (v s).2.2))
    {v : P → (Fin (p + 1) → ℝ) × (Set ℝ × Member D)}
    (hv : (cutsClass (positiveWindowClass D d) IsWindowLevel p).IsMember v) :
    (cutsClass (positiveWindowClass D d) IsWindowLevel p).IsMember
      fun z : P × unitInterval => ((v z.1).1,
        ({b | b ∈ commonWindow (v z.1) ∨ (0 < z.2 ∧ b ∈ T (v z.1))}, (v z.1).2.2)) := by
  have hπ : Continuous fun x : (P × unitInterval) × ℝ => (x.1.1, x.2) :=
    (continuous_fst.comp continuous_fst).prodMk continuous_snd
  have hin : ∀ s i, (v s).1 i ∈ commonWindow (v s) := fun s i =>
    ⟨((hv.2.2.1 s).2 i).1, mem_canWindow ((hv.2.2.1 s).2 i).2⟩
  refine ⟨hv.1.comp continuous_fst, fun i j => (hv.2.1 i j).preimage continuous_fst,
    fun z => ⟨(hv.2.2.1 z.1).1, fun i => ⟨Or.inl (hin z.1 i), ((hv.2.2.1 z.1).2 i).2⟩⟩,
    ⟨(confinedClass D d 1).comp hv.2.2.2.1.1 ⟨Prod.fst, continuous_fst⟩, ?_⟩,
    fun z => ⟨⟨_, Or.inl (hin z.1 0)⟩, fun a ha b hb hab =>
      ((hT v hv).2 z.1).2 a ?_ b ?_ hab⟩⟩
  · exact ((hv.2.2.2.1.2.inter (isOpen_canWindow (v := fun s => ((v s).1, (v s).2.2)) hv.1
        hv.2.2.2.1.1)).preimage hπ).union
      ((isOpen_lt continuous_const (continuous_subtype_val.comp
        (continuous_snd.comp continuous_fst))).inter ((hT v hv).1.2.preimage hπ))
  · exact ha.elim (fun h => hsub _ h) And.right
  · exact hb.elim (fun h => hsub _ h) And.right

/-- **Positive chains of cuts have canonical positive windows**, so forgetting the window is a
weak equivalence. -/
theorem isWeakEquivalence_diag_windowToPositiveCuts :
    HigherCat.IsWeakEquivalence (diag.map (windowToPositiveCuts D d)) := by
  refine isWeakEquivalence_diag_map _ fun Q => ?_
  set p := Q.unop.len
  let g : (positiveCuts D d).toSpace.obj Q ⟶
      (cutsClass (positiveWindowClass D d) IsWindowLevel p).space :=
    { app := fun _ => ↾fun w => ⟨fun s => ((w.1.1 s).1, (canWindow (w.1.1 s).1 (w.1.1 s).2,
          (w.1.1 s).2)), isMember_canWindow w.1.2 w.2⟩
      naturality := fun _ _ _ => rfl }
  refine HigherCat.isWeakEquivalence_of_homotopyInverse _ g ?_ rfl
  -- both windows enlarge their intersection
  let C := cutsClass (positiveWindowClass D d) (IsWindowLevel (D := D)) p
  have hbase : ∀ {P : Type} [TopologicalSpace P] (v : P → _), C.IsMember v →
      C.IsMember fun s => ((v s).1, (commonWindow (v s), (v s).2.2)) := fun v hv => by
    have h := C.comp (isMember_windowPath (fun x => x.2.1) (fun _ => inter_subset_left)
      (fun v hv => hv.2.2.2) hv) ((ContinuousMap.id _).prodMk (ContinuousMap.const _ 0))
    simpa [Function.comp_def] using h
  let mid : C.space ⟶ C.space := C.pushHom C (fun x => (x.1, (commonWindow x, x.2.2))) hbase
  have e₁ : HigherCat.HomotopyClass.mk mid = HigherCat.HomotopyClass.mk (𝟙 C.space) :=
    homotopyClass_mk_eq_of_path (F := C) (G := C)
      (fun t x => (x.1, ({b | b ∈ commonWindow x ∨ (0 < t ∧ b ∈ x.2.1)}, x.2.2)))
      (fun v hv => isMember_windowPath (fun x => x.2.1) (fun _ => inter_subset_left)
        (fun v hv => hv.2.2.2) hv) _ _
      (fun L x => funext fun s => Prod.ext rfl (Prod.ext (Set.ext fun b =>
        ⟨Or.inl, fun h => h.elim id fun h => absurd h.1 (lt_irrefl _)⟩) rfl))
      (fun L x => funext fun s => Prod.ext rfl (Prod.ext (Set.ext fun b =>
        ⟨fun h => Or.inr ⟨zero_lt_one, h⟩, fun h => h.elim And.left And.right⟩) rfl))
  have e₂ : HigherCat.HomotopyClass.mk mid =
      HigherCat.HomotopyClass.mk ((windowToPositiveCuts D d).app Q ≫ g) :=
    homotopyClass_mk_eq_of_path (F := C) (G := C)
      (fun t x => (x.1, ({b | b ∈ commonWindow x ∨ (0 < t ∧ b ∈ canWindow x.1 x.2.2)}, x.2.2)))
      (fun v hv => isMember_windowPath (fun x => canWindow x.1 x.2.2)
        (fun _ => inter_subset_right) (fun v hv => by
        have h := isMember_canWindow (v := fun s => ((v s).1, (v s).2.2)) ⟨hv.1, hv.2.1,
          fun s => ⟨(hv.2.2.1 s).1, fun i => ((hv.2.2.1 s).2 i).2⟩, hv.2.2.2.1.1⟩
          fun s _ _ hij => (hv.2.2.2.2 s).2 _ ((hv.2.2.1 s).2 _).1 _ ((hv.2.2.1 s).2 _).1
            ((hv.2.2.1 s).1 hij)
        exact h.2.2.2) hv) _ _
      (fun L x => funext fun s => Prod.ext rfl (Prod.ext (Set.ext fun b =>
        ⟨Or.inl, fun h => h.elim id fun h => absurd h.1 (lt_irrefl _)⟩) rfl))
      (fun L x => funext fun s => Prod.ext rfl (Prod.ext (Set.ext fun b =>
        ⟨fun h => Or.inr ⟨zero_lt_one, h⟩, fun h => h.elim And.right And.right⟩) rfl))
  exact e₂.symm.trans e₁

end StableMappingClass.PositiveBoundary
