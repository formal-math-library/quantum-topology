import Canon.Tangle.Higher.LittleDisks
import Canon.Lemmas.Tangle.Higher.Configuration
import Canon.Lemmas.Bordism.Higher.IntSimplex

/-!
# Tests for the action of the little disks on framed tangles in a disk

* The value on one input is the space of the tangles in the open unit disk, on no input the
  space of intervals, and in dimension zero on `m` inputs exactly the `m`-fold product of the
  value on one input: the Segal condition holds strictly there.
* An operator carries a point `u` of an input to `a u + b` and its planes along, copies of the
  framed point go to the parallel sheets over the centres, no input gives the empty tangle, and
  an input outside the domain is forgotten.
* Two copies of the whole disk are no operator, two tangent disks are one, and a moving disk is
  a simplex of operators.
-/

namespace HigherTangle

open CategoryTheory Opposite HigherBord

section Values

variable {r k l : ℕ} {kk : Fin (0 + k) → ℕ}

/-- The value on one input consists of the tangles all whose points have the sum of the squares
of their first `r` coordinates less than one. -/
theorem littleDisksTang_obj_one (L : SimplexCategory) (K : (Fin (0 + k) → SimplexCategory)ᵒᵖ) :
    Nonempty (((littleDisksTang r k).obj ⟨L, 1⟩).obj K ≃
      {σ : ((Tang r 0 k).obj K).obj (op L) //
        ∀ x ∈ TangSimplex.toPBordSimplex (r := r) (e := 0) (n := k)
            (k := fun i => (K.unop i).len) (l := L.len) σ |>.M, ∑ i, x.1 i ^ 2 < 1}) := by
  have key : ∀ x : Fin r → ℝ,
      WithLp.toLp 2 x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin r)) 1 ↔ ∑ i, x i ^ 2 < 1 := by
    intro x
    rw [EuclideanSpace.ball_zero_eq _ zero_le_one]
    simp
  exact ⟨{ toFun := fun T => ⟨T.tangle 0, fun x hx => (key _).1 (T.inDisk 0 x hx)⟩
           invFun := fun σ => ⟨(σ.1.I, fun _ => σ.1), fun _ => rfl, fun _ x hx =>
             (key _).2 (σ.2 x hx)⟩
           left_inv := fun T => DiskTuple.ext (T.I_eq 0)
             (funext fun i => by rw [Subsingleton.elim i 0])
           right_inv := fun _ => rfl }⟩

/-- The value on no input is the space of intervals. -/
theorem littleDisksTang_obj_zero (L : SimplexCategory) (K : (Fin (0 + k) → SimplexCategory)ᵒᵖ) :
    Function.Bijective
      (fun T : ((littleDisksTang r k).obj ⟨L, 0⟩).obj K =>
        (T.I : ∀ i, IntSimplex (K.unop i).len L.len)) :=
  ⟨fun _ _ h => DiskTuple.ext h (funext fun i => i.elim0),
    fun I => ⟨⟨(I, fun i => i.elim0), fun i => i.elim0, fun i => i.elim0⟩, rfl⟩⟩

/-- The space of values on no input is weakly contractible, as the unit object of a monoidal
`(∞, k)`-category is unique up to a contractible choice. -/
theorem littleDisksTang_zero_contractible (K : (Fin (0 + k) → SimplexCategory)ᵒᵖ) :
    HigherCat.IsWeakEquivalence (SemiCartesianMonoidalCategory.toUnit
      (DiskOperators.degrees r 0 ⋙ littleDisksTang r k ⋙
        (evaluation ((Fin (0 + k) → SimplexCategory)ᵒᵖ) Type).obj K : SSet.{0})) := by
  let e : (DiskOperators.degrees r 0 ⋙ littleDisksTang r k ⋙
      (evaluation ((Fin (0 + k) → SimplexCategory)ᵒᵖ) Type).obj K : SSet.{0}) ≅
        (IntN (0 + k)).obj K :=
    NatIso.ofComponents
      (fun L => (Equiv.ofBijective _ (littleDisksTang_obj_zero L.unop K)).toIso)
      fun _ => rfl
  convert (HigherCat.isWeakEquivalence_of_isIso e.hom).comp
    (IntN.isWeakEquivalence_toUnit (0 + k) K) using 1
  exact SemiCartesianMonoidalCategory.toUnit_unique _ _

/-- In dimension zero the value on `m` inputs is the product of `m` copies of the value on one
input: the strict Segal condition. -/
theorem littleDisksTang_segal_zero (L : SimplexCategory) (m : ℕ)
    (K : (Fin (0 + 0) → SimplexCategory)ᵒᵖ) :
    Function.Bijective fun (T : ((littleDisksTang r 0).obj ⟨L, m⟩).obj K) (i : Fin m) =>
      (⟨((T.tangle i).I, fun _ => T.tangle i), fun _ => rfl, fun _ => T.inDisk i⟩ :
        ((littleDisksTang r 0).obj ⟨L, 1⟩).obj K) := by
  refine ⟨fun T T' h => DiskTuple.ext (funext fun a => a.elim0) (funext fun i =>
    congrFun (congrArg DiskTuple.tangle (congrFun h i)) 0), fun F => ?_⟩
  refine ⟨⟨(fun a => a.elim0, fun i => DiskTuple.tangle (F i) 0), fun i => funext fun a => a.elim0,
    fun i => DiskTuple.inDisk (F i) 0⟩, funext fun i => DiskTuple.ext (funext fun a => a.elim0)
      (funext fun j => ?_)⟩
  rw [Subsingleton.elim j 0]

/-- On `m` inputs the value is the `m`-fold product of the value on one input over the space of
intervals: the Segal condition relative to the intervals. -/
theorem littleDisksTang_segal_intervals (L : SimplexCategory) (m : ℕ)
    (K : (Fin (0 + k) → SimplexCategory)ᵒᵖ) :
    Function.Bijective fun T : ((littleDisksTang r k).obj ⟨L, m⟩).obj K =>
      (⟨(T.I, fun i => ⟨((T.tangle i).I, fun _ => T.tangle i), fun _ => rfl, fun _ => T.inDisk i⟩),
        fun i => T.I_eq i⟩ : {p : (∀ a, IntSimplex (K.unop a).len L.len) ×
          (Fin m → ((littleDisksTang r k).obj ⟨L, 1⟩).obj K) // ∀ i, (p.2 i).I = p.1}) := by
  refine ⟨fun T T' h => DiskTuple.ext (congrArg (fun p => p.1.1) h)
    (funext fun i => congrArg (fun p => (p.1.2 i).tangle 0) h), fun p => ?_⟩
  refine ⟨⟨(p.1.1, fun i => (p.1.2 i).tangle 0), fun i => ((p.1.2 i).I_eq 0).trans (p.2 i),
    fun i => (p.1.2 i).inDisk 0⟩, Subtype.ext (Prod.ext rfl (funext fun i =>
      DiskTuple.ext ((p.1.2 i).I_eq 0) (funext fun j => ?_)))⟩
  rw [Subsingleton.elim j 0]

/-- The tangles of a tuple have the same intervals. -/
theorem DiskTuple.tangle_I_eq {m : ℕ} (T : DiskTuple r k kk l m) (i i' : Fin m) :
    (T.tangle i).I = (T.tangle i').I :=
  (T.I_eq i).trans (T.I_eq i').symm

end Values

section Operations

variable {r k l m p : ℕ} {kk : Fin (0 + k) → ℕ}

/-- The points of an output are the images `a u + b` of the points `u` of its inputs. -/
theorem DiskTuple.mem_operate_iff_exists_image (f : DiskOperator r l m p)
    (T : DiskTuple r k kk l m) (j : Fin p) (x : Total r (0 + k) l) :
    x ∈ ((DiskTuple.operate f T).tangle j).M ↔ ∃ i d, f.part i = some (j, d) ∧
      ∃ u : Fin r → ℝ, (u, x.2) ∈ (T.tangle i).M ∧
        x.1 = (d.disk x.2.2).radius • u + (d.disk x.2.2).centre.ofLp := by
  refine (DiskTuple.mem_operateAt_iff f T j x).trans (exists_congr fun i => exists_congr fun d =>
    and_congr_right fun _ => ⟨fun hx => ⟨_, hx, ?_⟩, ?_⟩)
  · rw [smul_inv_smul₀ (d.disk x.2.2).radius_pos.ne', sub_add_cancel]
  · rintro ⟨u, hu, hx⟩
    change (((d.disk x.2.2).radius⁻¹ • (x.1 - (d.disk x.2.2).centre.ofLp), x.2) :
      Total r (0 + k) l) ∈ (T.tangle i).M
    rwa [hx, add_sub_cancel_right, inv_smul_smul₀ (d.disk x.2.2).radius_pos.ne']

/-- The plane at the image of a point consists of the vectors that become vectors of the plane
at the point when their first `r` components are multiplied by the radius. -/
theorem DiskTuple.mem_operate_framing_iff (f : DiskOperator r l m p) (T : DiskTuple r k kk l m)
    {i : Fin m} {j : Fin p} {d : DiskFamily r l} (h : f.part i = some (j, d)) (s : ExtSimplex l)
    (v : EuclideanSpace ℝ (Fin r ⊕ Fin (0 + k))) (hv : v ∈ fibre (T.tangle i).M s)
    (hw : scaleV r (0 + k) (d.disk s).radius (d.disk s).radius_pos.ne' v +
      inlVec (0 + k) (d.disk s).centre.ofLp ∈ fibre ((DiskTuple.operate f T).tangle j).M s)
    (t : unitInterval) (u : EuclideanSpace ℝ (Fin r ⊕ Fin (0 + k))) :
    u ∈ ((((DiskTuple.operate f T).tangle j).framing s).toFun ⟨_, hw⟩ t).toSubmodule ↔
      scaleV r (0 + k) (d.disk s).radius (d.disk s).radius_pos.ne' u ∈
        (((T.tangle i).framing s).toFun ⟨v, hv⟩ t).toSubmodule := by
  have hback : affinePullbackVec (d.disk s).radius (d.disk s).radius_pos.ne'
      (d.disk s).centre.ofLp (scaleV r (0 + k) (d.disk s).radius (d.disk s).radius_pos.ne' v +
        inlVec (0 + k) (d.disk s).centre.ofLp) = v := by
    ext a
    rcases a with a | a
    · simp [inlVec, (d.disk s).radius_pos.ne']
    · simp [inlVec]
  have hmem : scaleV r (0 + k) (d.disk s).radius (d.disk s).radius_pos.ne' v +
      inlVec (0 + k) (d.disk s).centre.ofLp ∈ fibre (d.move (T.tangle i)).M s := by
    refine (fibre_affinePullback _ (fun s => (d.disk s).radius_pos.ne') _ _ s).symm.subset ?_
    change affinePullbackVec _ _ _ _ ∈ fibre (T.tangle i).M s
    rwa [hback]
  have e := (DiskTuple.isPart_operateAt f T h).2 s _ hmem hw t
  change u ∈ (((DiskTuple.operateAt f T j).framing s).toFun ⟨_, hw⟩ t).toSubmodule ↔ _
  rw [e]
  change u ∈ (RealGrassmannian.mapEquiv _ (((T.tangle i).framing s).toFun
    ⟨affinePullbackVec _ _ _ _, _⟩ t)).toSubmodule ↔ _
  erw [(T.tangle i).framing_congr_point s hback _ hv t]
  rw [RealGrassmannian.toSubmodule_mapEquiv,
    Submodule.mem_map]
  constructor
  · rintro ⟨z, hz, rfl⟩
    convert hz using 1
    ext a
    rcases a with a | a
    · simp [(d.disk s).radius_pos.ne']
    · simp
  · intro hu
    refine ⟨_, hu, ?_⟩
    ext a
    rcases a with a | a
    · simp [(d.disk s).radius_pos.ne']
    · simp

/-- The framed point lies in the open unit disk, so it is a value on one input. -/
theorem exists_diskTuple_point (m : ℕ) (kk : Fin (0 + k) → ℕ) (l : ℕ) :
    ∃ T : DiskTuple r k kk l m, ∀ i, T.tangle i = TangSimplex.point r 0 k kk l :=
  ⟨⟨(fun _ => standardIntervals _ l, fun _ => TangSimplex.point r 0 k kk l), fun _ => rfl,
    fun _ x hx => by
      have h0 : x.1 = 0 := hx.1
      rw [h0]
      simp⟩, fun _ => rfl⟩

/-- Copies of the framed point go to the parallel sheets over the centres of their disks. -/
theorem DiskTuple.operate_point (f : DiskOperator r l m p) (T : DiskTuple r k kk l m)
    (hT : ∀ i, T.tangle i = TangSimplex.point r 0 k kk l) (j : Fin p) (x : Total r (0 + k) l) :
    x ∈ ((DiskTuple.operate f T).tangle j).M ↔
      (∃ i d, f.part i = some (j, d) ∧ x.1 = (d.disk x.2.2).centre.ofLp) ∧
        x.2 ∈ boxFamily (k := kk) fun _ => standardIntervals _ l := by
  rw [DiskTuple.mem_operate_iff_exists_image]
  constructor
  · rintro ⟨i, d, h, u, hu, hx⟩
    rw [hT i] at hu
    obtain ⟨hu0, -, hbox⟩ := hu
    exact ⟨⟨i, d, h, by simpa [show u = 0 from hu0] using hx⟩, hbox⟩
  · rintro ⟨⟨i, d, h, hx⟩, hbox⟩
    refine ⟨i, d, h, 0, ?_, by simpa using hx⟩
    rw [hT i]
    exact ⟨rfl, fun b => b.elim0, hbox⟩

/-- With no input in its domain an output is the empty tangle on the common intervals: the
unit. -/
theorem DiskTuple.operate_empty (f : DiskOperator r l m p) (T : DiskTuple r k kk l m) (j : Fin p)
    (h : ∀ i d, f.part i ≠ some (j, d)) :
    (DiskTuple.operate f T).tangle j = TangSimplex.empty r T.I :=
  (DiskTuple.eq_operateAt f T j rfl (fun x => ⟨fun hx => absurd hx (Set.notMem_empty x),
    fun ⟨i, d, hd, _⟩ => absurd hd (h i d)⟩) fun i d hd => absurd hd (h i d)).symm

/-- Operators compose as the operadic composition does: the point placed by `v ↦ a v + b` after
`v ↦ a' v + b'` is at `a b' + b`. -/
theorem littleDisksTang_comp_point {L : SimplexCategory} {a b c : ℕ}
    (f : DiskOperator r L.len a b) (g : DiskOperator r L.len b c)
    {K : (Fin (0 + k) → SimplexCategory)ᵒᵖ} (T : ((littleDisksTang r k).obj ⟨L, a⟩).obj K)
    (hT : ∀ i, T.tangle i = TangSimplex.point r 0 k (fun d => (K.unop d).len) L.len) (o : Fin c)
    (x : Total r (0 + k) L.len) :
    x ∈ (DiskTuple.tangle (((littleDisksTang r k).map
      ((⟨𝟙 L, f⟩ : DiskOperators.Hom (r := r) ⟨L, a⟩ ⟨L, b⟩) ≫
        (⟨𝟙 L, g⟩ : DiskOperators.Hom (r := r) ⟨L, b⟩ ⟨L, c⟩))).app K T) o).M ↔
      (∃ i j d d', f.part i = some (j, d) ∧ g.part j = some (o, d') ∧
        x.1 = (d'.disk x.2.2).radius • (d.disk x.2.2).centre.ofLp +
          (d'.disk x.2.2).centre.ofLp) ∧
        x.2 ∈ boxFamily (k := fun d => (K.unop d).len) fun _ => standardIntervals _ L.len := by
  change x ∈ ((DiskTuple.operate ((f.restrict id).comp g)
    (DiskTuple.spatial id T)).tangle o).M ↔ _
  erw [DiskTuple.spatial_id, DiskOperator.restrict_id,
    DiskTuple.operate_point (f.comp g) T hT o x]
  refine and_congr_left fun _ => exists_congr fun i => ⟨?_, ?_⟩
  · rintro ⟨D, hD, hx⟩
    obtain ⟨j, d, d', hf, hg, rfl⟩ := (DiskOperator.compPart_eq_some_iff f g i o D).1 hD
    exact ⟨j, d, d', hf, hg, hx⟩
  · rintro ⟨j, d, d', hf, hg, hx⟩
    exact ⟨d'.comp d, (DiskOperator.compPart_eq_some_iff f g i o _).2 ⟨j, d, d', hf, hg, rfl⟩, hx⟩

end Operations

section Operators

/-- Two copies of the whole disk over one output are no operator. -/
theorem not_exists_operator_id_id (r l : ℕ) :
    ¬ ∃ f : DiskOperator r l 2 1, ∀ i, f.part i = some (0, DiskFamily.id r l) := by
  rintro ⟨f, hf⟩
  have h := Set.disjoint_left.1
    (f.apart 0 1 0 _ _ (hf 0) (hf 1) (by decide) (ExtSimplex.vertex 0))
  refine @h (0 : EuclideanSpace ℝ (Fin r)) ?_ ?_ <;> simp [DiskFamily.id]

/-- The two tangent disks of radius one half in the line form an operator. -/
theorem exists_operator_tangent (l : ℕ) :
    ∃ (f : DiskOperator 1 l 2 1) (d d' : DiskFamily 1 l), f.part 0 = some (0, d) ∧
      f.part 1 = some (0, d') ∧ ∀ s, (d.disk s).radius = 1 / 2 ∧ (d'.disk s).radius = 1 / 2 ∧
        (d.disk s).centre = EuclideanSpace.single 0 (1 / 2) ∧
        (d'.disk s).centre = EuclideanSpace.single 0 (-(1 / 2)) := by
  let half : ∀ c : ℝ, |c| = 1 / 2 → DiskFamily 1 l := fun c hc =>
    ⟨fun _ => ⟨1 / 2, EuclideanSpace.single 0 c, by norm_num, by
        rw [PiLp.norm_single, Real.norm_eq_abs, hc]; norm_num,
        fun h => absurd h (not_subsingleton _)⟩,
      ExtSimplex.isSmooth_const _, ExtSimplex.isSmooth_const _⟩
  let d := half (1 / 2) (by norm_num)
  let d' := half (-(1 / 2)) (by norm_num)
  have hap : ∀ s, (d.disk s).Apart (d'.disk s) := fun s => by
    rw [Operad.LittleDisk.apart_iff]
    change (1 / 2 : ℝ) + 1 / 2 ≤
      ‖EuclideanSpace.single (0 : Fin 1) (1 / 2 : ℝ) - EuclideanSpace.single 0 (-(1 / 2))‖
    rw [EuclideanSpace.norm_eq]
    norm_num
  refine ⟨⟨![some (0, d), some (0, d')], fun i i' j a a' h h' hne s => ?_⟩, d, d', rfl, rfl,
    fun s => ⟨rfl, rfl, rfl, rfl⟩⟩
  fin_cases i <;> fin_cases i' <;>
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Fin.mk_one, Fin.zero_eta,
      Option.some.injEq, Prod.mk.injEq] at h h'
  · exact absurd rfl hne
  · rw [← h.2, ← h'.2]; exact hap s
  · rw [← h.2, ← h'.2]; exact Disjoint.symm (hap s)
  · exact absurd rfl hne

/-- A disk whose centre moves is a simplex of operators: the operators form spaces. -/
theorem exists_operator_moving :
    ∃ (f : DiskOperator 1 1 1 1) (d : DiskFamily 1 1), f.part 0 = some (0, d) ∧
      (d.disk (ExtSimplex.vertex 0)).centre ≠ (d.disk (ExtSimplex.vertex 1)).centre := by
  let d : DiskFamily 1 1 :=
    ⟨fun s => ⟨1 / 2, EuclideanSpace.single 0 (Real.smoothTransition (s.1 1) / 2),
        by norm_num, by
          rw [PiLp.norm_single, Real.norm_eq_abs,
            abs_of_nonneg (div_nonneg (Real.smoothTransition.nonneg _) zero_le_two)]
          linarith [Real.smoothTransition.le_one (s.1 1)],
        fun h => absurd h (not_subsingleton _)⟩,
      ExtSimplex.isSmooth_const _, fun y _ => Real.smoothTransition (y 1) / 2,
        contDiff_pi.2 fun _ =>
          (Real.smoothTransition.contDiff.comp (contDiff_apply ℝ ℝ 1)).div_const 2,
        fun s => funext fun i => by simp [Subsingleton.elim i 0]⟩
  refine ⟨⟨fun _ => some (0, d), fun i i' _ _ _ _ _ hne => absurd (Subsingleton.elim i i') hne⟩,
    d, rfl, fun h => ?_⟩
  have h0 := congrArg (fun z : EuclideanSpace ℝ (Fin 1) => z 0) h
  simp [d, ExtSimplex.vertex] at h0

/-- An operator may forget inputs, and then returns the others unchanged. -/
theorem exists_operator_forget {r k l : ℕ} {kk : Fin (0 + k) → ℕ} (T : DiskTuple r k kk l 2) :
    ∃ f : DiskOperator r l 2 1, f.part 1 = none ∧
      (DiskTuple.operate f T).tangle 0 = T.tangle 0 := by
  refine ⟨⟨![some (0, DiskFamily.id r l), none], fun i i' j a a' h h' hne _ => ?_⟩, rfl, ?_⟩
  · fin_cases i <;> fin_cases i' <;> simp at h h' hne
  · refine (DiskTuple.eq_operateAt _ T 0 (T.I_eq 0) (fun x => ?_) fun i d hd => ?_).symm
    · constructor
      · exact fun hx => ⟨0, DiskFamily.id r l, rfl, by rwa [DiskFamily.id_move]⟩
      · rintro ⟨i, d, hd, hx⟩
        fin_cases i <;> simp [DiskOperator.part] at hd
        subst hd
        rwa [DiskFamily.id_move] at hx
    · fin_cases i <;> simp [DiskOperator.part] at hd
      subst hd
      rw [DiskFamily.id_move]
      exact ⟨subset_rfl, fun _ _ _ _ _ => rfl⟩

end Operators

end HigherTangle
