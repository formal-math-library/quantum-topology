import Canon.Other.Proofs.StableHomotopy.SphereSource
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# The universal family of spheres

Let `H` be a group over `O(ι)` that is transitive on unit vectors, and `N` the stabiliser in `H` of
the coordinate `m`. The unit spheres of the frames in `ℝ^ι ⊕ ℝ^q` are a family over the orbit space
`(EK × frames) / H`, a model of the classifying space of `H`, and its Pontryagin–Thom collapse lands
in the Madsen–Tillmann spectrum of `N`: a point near the sphere with direction `u` goes to the frame
rotated to have `u` as its `m`th vector, with the radial and normal coordinates. A group element
normalising `H` and fixing `m` acts on source and target compatibly.
-/

noncomputable section

namespace Canon

namespace StableHomotopy

open CategoryTheory OnePoint Topology Set
open scoped unitInterval

variable {ι : Type} [Fintype ι] [DecidableEq ι] {q : ℕ}

namespace Frame

/-- The frame viewed in one more auxiliary coordinate, the new one last. -/
def append (f : Frame ι q) : Frame ι (q + 1) :=
  ⟨fun i => Sum.elim (f.1 i ∘ Sum.inl) (Fin.snoc (f.1 i ∘ Sum.inr) 0), fun i j => by
    rw [← f.2 i j, Fintype.sum_sum_type, Fintype.sum_sum_type, Fin.sum_univ_castSucc]
    simp⟩

theorem continuous_append : Continuous (append : Frame ι q → Frame ι (q + 1)) := by
  refine Continuous.subtype_mk (continuous_pi fun i => continuous_pi fun k => ?_) _
  rcases k with a | a
  · simpa using continuous_coord i (Sum.inl a)
  · induction a using Fin.lastCases with
    | last => simpa using continuous_const
    | cast a => simpa using continuous_coord i (Sum.inr a)

theorem append_smul (A : Matrix.orthogonalGroup ι ℝ) (f : Frame ι q) :
    (A • f).append = A • f.append := by
  refine Subtype.ext (funext fun j => ?_)
  ext (k | k)
  · simp [append, smul_coe]
  · induction k using Fin.lastCases <;> simp [append, smul_coe]

theorem append_raise (f : Frame ι q) : f.raise.append = f.append.raise := by
  refine Subtype.ext (funext fun i => ?_)
  ext (k | k)
  · simp [append, raise]
  · induction k using Fin.cases with
    | zero =>
      simp only [append, raise, Sum.elim_inr, Fin.cons_zero]
      rw [← Fin.castSucc_zero, Fin.snoc_castSucc]
      simp
    | succ k =>
      simp only [append, raise, Sum.elim_inr, Fin.cons_succ, Function.comp_apply]
      induction k using Fin.lastCases with
      | last => rw [Fin.succ_last]; simp
      | cast k => simp [- Fin.castSucc_succ, Fin.succ_castSucc]

end Frame

/-- The splitting off of the last auxiliary coordinate. -/
def splitLast (q : ℕ) : Ambient ι (q + 1) ≃ₜ ℝ × Ambient ι q where
  toFun w := (w (Sum.inr (Fin.last q)), fun k => w (k.map id Fin.castSucc))
  invFun p := Sum.elim (p.2 ∘ Sum.inl) (Fin.snoc (p.2 ∘ Sum.inr) p.1)
  left_inv w := by
    ext (k | k)
    · rfl
    · induction k using Fin.lastCases <;> simp
  right_inv p := by
    refine Prod.ext (by simp) (funext fun k => ?_)
    rcases k with k | k <;> simp
  continuous_toFun := (continuous_apply _).prodMk (continuous_pi fun _ => continuous_apply _)
  continuous_invFun := by
    refine continuous_pi fun k => ?_
    rcases k with a | a
    · simp only [Sum.elim_inl, Function.comp_apply]
      fun_prop
    · induction a using Fin.lastCases with
      | last => simpa using continuous_fst
      | cast a =>
        simpa [Function.comp_def] using
          (continuous_apply (Sum.inr a)).comp (continuous_snd (X := ℝ) (Y := Ambient ι q))

/-- A vector with a last coordinate, as a point of `I × OnePoint (ℝ^ι ⊕ ℝ^q)`. -/
def appendChart (q : ℕ) (w : Ambient ι (q + 1)) : I × OnePoint (Ambient ι q) :=
  (intervalChart (splitLast q w).1, ((splitLast q w).2 : OnePoint (Ambient ι q)))

omit [Fintype ι] [DecidableEq ι] in
theorem isOpenEmbedding_appendChart (q : ℕ) :
    IsOpenEmbedding (appendChart q : Ambient ι (q + 1) → _) :=
  (isOpenEmbedding_intervalChart.prodMap OnePoint.isOpenEmbedding_coe).comp
    (splitLast q).isOpenEmbedding

/-- A point of the compactification with a parameter of the interval as its last coordinate. -/
def appendVector (q : ℕ) : I × OnePoint (Ambient ι q) → OnePoint (Ambient ι (q + 1)) :=
  collapseMap (appendChart q)

omit [Fintype ι] [DecidableEq ι] in
theorem appendVector_chart (x : ℝ) (v : Ambient ι q) :
    appendVector q (intervalChart x, (v : OnePoint (Ambient ι q))) =
      ((splitLast q).symm (x, v) : OnePoint (Ambient ι (q + 1))) := by
  have h : appendChart q ((splitLast q).symm (x, v)) = (intervalChart x, (v : OnePoint _)) := by
    simp [appendChart]
  rw [appendVector, collapseMap, ← h, (isOpenEmbedding_appendChart q).injective.extend_apply]

/-- A parameter of the interval is an endpoint or the chart of a real number. -/
theorem intervalChart_cases (t : I) : t = 0 ∨ t = 1 ∨ ∃ x, intervalChart x = t := by
  by_cases h0 : t = 0
  · exact Or.inl h0
  by_cases h1 : t = 1
  · exact Or.inr (Or.inl h1)
  have ht0 : (0 : ℝ) < t := lt_of_le_of_ne t.2.1 fun h => h0 (Subtype.ext h.symm)
  have ht1 : (t : ℝ) < 1 := lt_of_le_of_ne t.2.2 fun h => h1 (Subtype.ext h)
  refine Or.inr (Or.inr ⟨(orderIsoIooNegOneOne ℝ).symm
    ⟨2 * t - 1, by constructor <;> linarith⟩, Subtype.ext ?_⟩)
  simp [intervalChart]

omit [Fintype ι] [DecidableEq ι] in
theorem appendVector_collapse (q : ℕ) (t : I) (v : OnePoint (Ambient ι q))
    (h : t = 0 ∨ t = 1 ∨ v = ∞) : appendVector q (t, v) = ∞ := by
  unfold appendVector collapseMap
  refine (Function.extend_apply' _ _ _ ?_).trans rfl
  rintro ⟨w, hw⟩
  simp only [appendChart, Prod.mk.injEq] at hw
  obtain ⟨rfl, rfl⟩ := hw
  rcases h with h | h | h
  · have h' := congrArg Subtype.val h
    simp only [intervalChart, Set.Icc.coe_zero] at h'
    linarith [(orderIsoIooNegOneOne ℝ (splitLast q w).1).2.1]
  · have h' := congrArg Subtype.val h
    simp only [intervalChart, Set.Icc.coe_one] at h'
    linarith [(orderIsoIooNegOneOne ℝ (splitLast q w).1).2.2]
  · exact coe_ne_infty _ h

omit [Fintype ι] [DecidableEq ι] in
/-- Adding a first and adding a last coordinate commute. -/
theorem appendVector_suspendVector (t s : I) (v : OnePoint (Ambient ι q)) :
    appendVector (q + 1) (t, suspendVector q (s, v)) =
      suspendVector (q + 1) (s, appendVector q (t, v)) := by
  induction v using OnePoint.rec with
  | infty =>
    rw [suspendVector_collapse q s ∞ (.inr (.inr rfl)),
      appendVector_collapse q t ∞ (.inr (.inr rfl)),
      appendVector_collapse _ t ∞ (.inr (.inr rfl)),
      suspendVector_collapse _ s ∞ (.inr (.inr rfl))]
  | coe v =>
    rcases intervalChart_cases t with rfl | rfl | ⟨x, rfl⟩
    · rw [appendVector_collapse _ 0 _ (.inl rfl), appendVector_collapse _ 0 _ (.inl rfl),
        suspendVector_collapse _ s ∞ (.inr (.inr rfl))]
    · rw [appendVector_collapse _ 1 _ (.inr (.inl rfl)), appendVector_collapse _ 1 _ (.inr (.inl rfl)),
        suspendVector_collapse _ s ∞ (.inr (.inr rfl))]
    rcases intervalChart_cases s with rfl | rfl | ⟨y, rfl⟩
    · rw [suspendVector_collapse _ 0 _ (.inl rfl), suspendVector_collapse _ 0 _ (.inl rfl),
        appendVector_collapse _ _ ∞ (.inr (.inr rfl))]
    · rw [suspendVector_collapse _ 1 _ (.inr (.inl rfl)), suspendVector_collapse _ 1 _ (.inr (.inl rfl)),
        appendVector_collapse _ _ ∞ (.inr (.inr rfl))]
    rw [suspendVector_chart, appendVector_chart, appendVector_chart, suspendVector_chart]
    congr 1
    ext (k | k)
    · simp [splitFirst, splitLast]
    · induction k using Fin.cases with
      | zero =>
        simp only [splitFirst, splitLast, Homeomorph.homeomorph_mk_coe_symm, Equiv.coe_fn_symm_mk,
          Sum.elim_inr, Fin.cons_zero]
        rw [← Fin.castSucc_zero, Fin.snoc_castSucc]
        simp
      | succ k =>
        simp only [splitFirst, splitLast, Homeomorph.homeomorph_mk_coe_symm, Equiv.coe_fn_symm_mk,
          Sum.elim_inr, Fin.cons_succ, Function.comp_apply]
        induction k using Fin.lastCases with
        | last => rw [Fin.succ_last]; simp
        | cast k => simp [- Fin.castSucc_succ, Fin.succ_castSucc]

/-- The coordinates of the orthogonal projection of a vector on a frame. -/
def frameCoord (f : Frame ι q) (x : Ambient ι q) (i : ι) : ℝ := ∑ k, f.1 i k * x k

/-- The length of the orthogonal projection of a vector on a frame. -/
def frameRadius (f : Frame ι q) (x : Ambient ι q) : ℝ := Real.sqrt (∑ i, frameCoord f x i ^ 2)

/-- The part of a vector orthogonal to a frame. -/
def perp (f : Frame ι q) (x : Ambient ι q) : Ambient ι q :=
  x - ∑ i, frameCoord f x i • f.1 i

/-- The radial parameter: the open shell of radii between `1/2` and `3/2` becomes the open
interval. -/
def radial (r : ℝ) : I := Set.projIcc 0 1 zero_le_one (r - 1 / 2)

theorem sum_mul_perp (f : Frame ι q) (x : Ambient ι q) (i : ι) :
    ∑ k, f.1 i k * perp f x k = 0 := by
  simp only [perp, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_sub,
    Finset.sum_sub_distrib, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hf : ∀ j, ∑ k, f.1 i k * f.1 j k = if i = j then 1 else 0 := fun j => f.2 i j
  simp only [mul_left_comm (f.1 i _), ← Finset.mul_sum, hf]
  simp [frameCoord]

theorem continuous_frameCoord (i : ι) :
    Continuous fun p : Frame ι q × Ambient ι q => frameCoord p.1 p.2 i :=
  continuous_finsetSum _ fun k _ => ((Frame.continuous_coord i k).comp continuous_fst).mul
    ((continuous_apply k).comp continuous_snd)

theorem continuous_frameRadius :
    Continuous fun p : Frame ι q × Ambient ι q => frameRadius p.1 p.2 :=
  Real.continuous_sqrt.comp (continuous_finsetSum _ fun i _ => (continuous_frameCoord i).pow 2)

theorem continuous_perp : Continuous fun p : Frame ι q × Ambient ι q => perp p.1 p.2 :=
  continuous_snd.sub (continuous_finsetSum _ fun i _ => (continuous_frameCoord i).smul
    ((continuous_apply i).comp (continuous_subtype_val.comp continuous_fst)))

/-- The normal coordinates of a point near the sphere: the radial one as a new last coordinate
beside the part orthogonal to the frame; elsewhere the point at infinity. -/
def collapseVector (p : Frame ι q × OnePoint (Ambient ι q)) : OnePoint (Ambient ι (q + 1)) :=
  OnePoint.elim p.2 ∞ fun x =>
    appendVector q (radial (frameRadius p.1 x), (perp p.1 x : OnePoint (Ambient ι q)))

@[simp]
theorem collapseVector_infty (f : Frame ι q) : collapseVector (f, ∞) = ∞ := rfl

theorem collapseVector_coe (f : Frame ι q) (x : Ambient ι q) :
    collapseVector (f, (x : OnePoint (Ambient ι q))) =
      appendVector q (radial (frameRadius f x), (perp f x : OnePoint (Ambient ι q))) := rfl

instance : CompactSpace (Frame ι q) := by
  refine isCompact_iff_compactSpace (s := {f : ι → Ambient ι q |
    ∀ i j, ∑ k, f i k * f j k = if i = j then 1 else 0}).1 ?_
  refine (isCompact_univ_pi fun _ : ι => isCompact_univ_pi fun _ : ι ⊕ Fin q =>
    isCompact_Icc (a := (-1 : ℝ)) (b := 1)).of_isClosed_subset ?_ ?_
  · simp only [Set.ofPred_forall]
    exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_eq
      (continuous_finsetSum _ fun k _ => (continuous_apply_apply i k).mul
        (continuous_apply_apply j k)) continuous_const
  · intro f hf i _ k _
    have h := hf i i
    rw [if_pos rfl] at h
    have : f i k * f i k ≤ 1 :=
      h ▸ Finset.single_le_sum (fun k _ => mul_self_nonneg (f i k)) (Finset.mem_univ k)
    exact ⟨by nlinarith, by nlinarith⟩

theorem continuous_collapseVector :
    Continuous (collapseVector : Frame ι q × OnePoint (Ambient ι q) → _) := by
  let c : Frame ι q × Ambient ι q → Frame ι q × OnePoint (Ambient ι q) := Prod.map id (↑)
  have hc : IsOpenEmbedding c := IsOpenEmbedding.id.prodMap OnePoint.isOpenEmbedding_coe
  have hg : Continuous (collapseVector ∘ c) :=
    (continuous_collapseMap (isOpenEmbedding_appendChart q)).comp
      ((continuous_projIcc.comp (continuous_frameRadius.sub continuous_const)).prodMk
        (OnePoint.continuous_coe.comp continuous_perp))
  refine continuous_def.2 fun s hs => ?_
  by_cases hinf : ∞ ∈ s
  · have hK := (isOpen_iff_of_mem' hinf).1 hs
    let L : Set (Frame ι q × Ambient ι q) := (collapseVector ∘ c) ⁻¹' sᶜ
    have hL : IsCompact L := by
      let back : Frame ι q × (ι → ℝ) × Ambient ι (q + 1) → Frame ι q × Ambient ι q :=
        fun z => (z.1, (splitLast q z.2.2).2 + ∑ i, z.2.1 i • z.1.1 i)
      have hb : Continuous back := continuous_fst.prodMk
        (((continuous_snd.comp (splitLast q).continuous).comp
          (continuous_snd.comp continuous_snd)).add
          (continuous_finsetSum _ fun i _ =>
            ((continuous_apply i).comp (continuous_fst.comp continuous_snd)).smul
              ((continuous_apply i).comp (continuous_subtype_val.comp continuous_fst))))
      refine ((isCompact_univ.prod ((isCompact_univ_pi fun _ : ι =>
        isCompact_Icc (a := (-2 : ℝ)) (b := 2)).prod hK.1)).image hb).of_isClosed_subset
          (hs.isClosed_compl.preimage hg) ?_
      rintro ⟨f, x⟩ hx
      have hx' : appendVector q (radial (frameRadius f x), (perp f x : OnePoint _)) ∉ s := hx
      rcases intervalChart_cases (radial (frameRadius f x)) with h | h | ⟨τ, hτ⟩
      · exact absurd hinf (by rwa [appendVector_collapse q _ _ (.inl h)] at hx')
      · exact absurd hinf (by rwa [appendVector_collapse q _ _ (.inr (.inl h))] at hx')
      rw [← hτ, appendVector_chart] at hx'
      refine ⟨(f, frameCoord f x, (splitLast q).symm (τ, perp f x)), ⟨mem_univ _, fun i _ => ?_, hx'⟩,
        Prod.ext rfl ?_⟩
      · have hr : frameRadius f x ≤ 2 := by
          by_contra hlt
          have h1 : radial (frameRadius f x) = 1 :=
            Set.projIcc_of_right_le _ (by linarith [not_le.1 hlt])
          have h1' := congrArg Subtype.val (hτ.trans h1)
          simp only [intervalChart, Set.Icc.coe_one] at h1'
          linarith [(orderIsoIooNegOneOne ℝ τ).2.2]
        have ha : |frameCoord f x i| ≤ frameRadius f x := by
          rw [← Real.sqrt_sq_eq_abs]
          exact Real.sqrt_le_sqrt
            (Finset.single_le_sum (fun j _ => sq_nonneg (frameCoord f x j)) (Finset.mem_univ i))
        exact abs_le.1 (ha.trans hr)
      · simp [back, perp]
    have e : collapseVector ⁻¹' s = (c '' L)ᶜ := by
      ext ⟨f, x⟩
      induction x using OnePoint.rec with
      | infty =>
        simp only [Set.mem_preimage, collapseVector_infty, hinf, true_iff, Set.mem_compl_iff,
          Set.mem_image]
        rintro ⟨⟨g, y⟩, -, h⟩
        exact coe_ne_infty y (congrArg Prod.snd h)
      | coe y =>
        change _ ↔ c (f, y) ∉ c '' L
        rw [hc.injective.mem_set_image]
        simp [L, c]
    rw [e, isOpen_compl_iff]
    exact (hL.image hc.continuous).isClosed
  · have e : collapseVector ⁻¹' s = c '' ((collapseVector ∘ c) ⁻¹' s) := by
      ext ⟨f, x⟩
      induction x using OnePoint.rec with
      | infty =>
        simp only [Set.mem_preimage, collapseVector_infty, hinf, false_iff, Set.mem_image]
        rintro ⟨⟨g, y⟩, -, h⟩
        exact coe_ne_infty y (congrArg Prod.snd h)
      | coe y =>
        change _ ↔ c (f, y) ∈ c '' _
        rw [hc.injective.mem_set_image]
        rfl
    rw [e]
    exact hc.isOpenMap _ (hs.preimage hg)

namespace ThomDatum

variable (D : ThomDatum ι)

theorem continuous_smulSpherePoint (g : D.K) : Continuous (D.smulSpherePoint (q := q) g) :=
  ((continuous_const_smul g).comp continuous_fst).prodMk
    (((Frame.continuous_smul_const _).comp (continuous_fst.comp continuous_snd)).prodMk
      (continuous_snd.comp continuous_snd))

namespace SphereFibration

variable {D} (S : D.SphereFibration)

theorem continuous_coord_ρ (i j : ι) : Continuous fun g : D.K => (D.ρ g).1 i j :=
  (continuous_subtype_val.comp D.continuous_ρ).matrix_elem i j

/-- The elements that normalise the group and fix the coordinate `m`. -/
def symmetries : Subgroup D.K where
  carrier := {g | (∀ h, g * h * g⁻¹ ∈ S.group ↔ h ∈ S.group) ∧
    ∀ j, (D.ρ g).1 S.last j = if S.last = j then 1 else 0}
  mul_mem' {a b} ha hb := by
    refine ⟨fun h => ?_, fun j => ?_⟩
    · rw [← hb.1 h, ← ha.1 (b * h * b⁻¹)]
      simp only [mul_inv_rev, mul_assoc]
    · simp [map_mul, Matrix.mul_apply, ha.2, hb.2]
  one_mem' := ⟨fun h => by simp, fun j => by simp [Matrix.one_apply]⟩
  inv_mem' {a} ha := by
    refine ⟨fun h => ?_, fun j => ?_⟩
    · rw [← ha.1 (a⁻¹ * h * a⁻¹⁻¹)]
      simp [mul_assoc]
    · rw [show (D.ρ a⁻¹).1 = Matrix.transpose (D.ρ a).1 by rw [map_inv]; rfl]
      exact column_of_row ha.2 j

theorem conj_mem_N {g : D.K} (hg : g ∈ S.symmetries) {n : D.K} (hn : n ∈ D.N) :
    g * n * g⁻¹ ∈ D.N := by
  rw [S.mem_N] at hn ⊢
  refine ⟨(hg.1 n).2 hn.1, fun j => ?_⟩
  have hi := (inv_mem hg : g⁻¹ ∈ S.symmetries).2
  rw [map_inv] at hi
  simp [map_mul, Matrix.mul_apply, hg.2, hn.2, column_of_row hg.2]

/-- Translation of a class by a symmetry, on `EK` and on the frame. -/
def smulSphereClass (g : S.symmetries) :
    Quotient (S.sphereSetoid q) → Quotient (S.sphereSetoid q) :=
  Quotient.map (D.smulSpherePoint g) fun a b h => by
    rcases h with h | ⟨k, hk, rfl⟩
    · exact Or.inl h
    · exact Or.inr ⟨g * k * (g : D.K)⁻¹, (g.2.1 k).2 hk,
        by simp [← D.smulSpherePoint_mul]⟩

theorem continuous_smulSphereClass (g : S.symmetries) :
    Continuous (S.smulSphereClass (q := q) g) :=
  (D.continuous_smulSpherePoint g).quotient_map' _

/-- The translation in each level. -/
def translateLevel (g : S.symmetries) : ∀ n, C(S.SphereSpace n, S.SphereSpace n)
  | 0 => ContinuousMap.id _
  | _ + 1 => ⟨S.smulSphereClass g, S.continuous_smulSphereClass g⟩

/-- Translation of the source of the family of spheres by a symmetry. -/
def sphereSmulHom (g : S.symmetries) : S.sphereSource ⟶ S.sphereSource where
  app := S.translateLevel g
  map_base n := by
    rcases n with _ | q
    · rfl
    · exact Quotient.sound (Or.inl ⟨rfl, rfl⟩)
  comm n t := by
    rcases n with _ | q
    · intro _; exact Quotient.sound (Or.inl ⟨rfl, rfl⟩)
    · intro x
      induction (x : Quotient (S.sphereSetoid q)) using Quotient.inductionOn with
      | _ a => exact congrArg (Quotient.mk _) (D.suspendSpherePoint_smul g t a).symm

/-- The action of the symmetries on the source of the family of spheres. -/
def sphereAction : S.symmetries →* End S.sphereSource where
  toFun := S.sphereSmulHom
  map_one' := Spectrum.Hom.ext (funext fun n => ContinuousMap.ext (by
    rcases n with _ | q
    · intro _; rfl
    · intro x
      induction (x : Quotient (S.sphereSetoid q)) using Quotient.inductionOn with
      | _ a => exact congrArg (Quotient.mk _) (D.smulSpherePoint_one a)))
  map_mul' g h := Spectrum.Hom.ext (funext fun n => ContinuousMap.ext (by
    rcases n with _ | q
    · intro _; rfl
    · intro x
      induction (x : Quotient (S.sphereSetoid q)) using Quotient.inductionOn with
      | _ a => exact congrArg (Quotient.mk _) (D.smulSpherePoint_mul g h a)))

/-- Translation of the classes by a symmetry. -/
def smulClass (g : S.symmetries) : D.ThomSpace q → D.ThomSpace q :=
  Quotient.map ((g : D.K) • ·) fun a b h => by
    rcases h with ⟨ha, hb⟩ | ⟨n, hn, rfl⟩
    · exact Or.inl ⟨ha, hb⟩
    · exact Or.inr ⟨g * n * (g : D.K)⁻¹, S.conj_mem_N g.2 hn, by simp [mul_smul]⟩

/-- Translation of the Madsen–Tillmann spectrum of `N` by a symmetry. -/
def smulHom (g : S.symmetries) : D.madsenTillmann ⟶ D.madsenTillmann where
  app _ := ⟨S.smulClass g, (D.continuous_smul_point g).quotient_map' _⟩
  map_base _ := Quotient.sound (Or.inl ⟨rfl, rfl⟩)
  comm q t x := by
    induction x using Quotient.inductionOn with
    | _ a => exact congrArg (Quotient.mk _) (D.smul_suspendPoint g t a).symm

/-- The action of the symmetries on the Madsen–Tillmann spectrum of `N`. -/
def targetAction : S.symmetries →* End D.madsenTillmann where
  toFun := S.smulHom
  map_one' := Spectrum.Hom.ext (funext fun n => ContinuousMap.ext fun x => by
    induction x using Quotient.inductionOn with
    | _ a => exact congrArg (Quotient.mk _) (one_smul D.K a))
  map_mul' g h := Spectrum.Hom.ext (funext fun n => ContinuousMap.ext fun x => by
    induction x using Quotient.inductionOn with
    | _ a => exact congrArg (Quotient.mk _) (mul_smul (g : D.K) h a))

/-- The pairs of a source point and an element of the group rotating the coordinate `m` to the
direction of the point, so that the frame it gives is tangent to the sphere there. -/
def Rotated (p : D.SpherePoint q × S.group) : Prop :=
  ∀ x : Ambient ι q, p.1.2.2 = (x : OnePoint (Ambient ι q)) → ∀ j,
    frameRadius p.1.2.1 x * (D.ρ (p.2 : D.K)).1 S.last j = frameCoord p.1.2.1 x j

theorem exists_rotated (a : D.SpherePoint q) : ∃ h, S.Rotated (a, h) := by
  induction hv : a.2.2 using OnePoint.rec with
  | infty =>
    exact ⟨1, fun x hx => absurd (hv.symm.trans hx).symm (coe_ne_infty x)⟩
  | coe x =>
    suffices ∃ h : S.group, ∀ j,
        frameRadius a.2.1 x * (D.ρ (h : D.K)).1 S.last j = frameCoord a.2.1 x j by
      obtain ⟨h, hh⟩ := this
      exact ⟨h, fun y hy j => by
        obtain rfl := OnePoint.coe_injective (hv.symm.trans hy)
        exact hh j⟩
    by_cases hr : frameRadius a.2.1 x = 0
    · refine ⟨1, fun j => ?_⟩
      rw [hr, zero_mul]
      have h0 := (Real.sqrt_eq_zero (Finset.sum_nonneg fun i _ =>
        sq_nonneg (frameCoord a.2.1 x i))).1 hr
      exact (pow_eq_zero_iff two_ne_zero).1
        ((Finset.sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg _).1 h0 j (Finset.mem_univ j)) |>.symm
    · obtain ⟨h, hg, hh⟩ := S.exists_row (fun j => frameCoord a.2.1 x j / frameRadius a.2.1 x) (by
        simp only [div_pow, ← Finset.sum_div]
        rw [frameRadius, Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _), div_self]
        intro h0
        exact hr (by rw [frameRadius, h0, Real.sqrt_zero]))
      exact ⟨⟨h, hg⟩, fun j => by rw [hh]; exact mul_div_cancel₀ _ hr⟩

/-- The point over the sphere given by a rotation. -/
def rotatedPoint (p : D.SpherePoint q × S.group) : D.Point (q + 1) :=
  ⟨((p.2 : D.K) • p.1.1, D.ρ (p.2 : D.K) • p.1.2.1.append, collapseVector p.1.2),
    fun w hw i => by
      obtain ⟨⟨e, f, x⟩, h, hg⟩ := p
      induction x using OnePoint.rec with
      | infty => exact absurd hw.symm (coe_ne_infty w)
      | coe x =>
        simp only [collapseVector_coe] at hw
        rcases intervalChart_cases (radial (frameRadius f x)) with h' | h' | ⟨τ, hτ⟩
        · rw [appendVector_collapse q _ _ (.inl h')] at hw
          exact absurd hw.symm (coe_ne_infty w)
        · rw [appendVector_collapse q _ _ (.inr (.inl h'))] at hw
          exact absurd hw.symm (coe_ne_infty w)
        · rw [← hτ, appendVector_chart] at hw
          obtain rfl := OnePoint.coe_injective hw
          have h0 : ∀ j, ∑ k, f.append.1 j k * (splitLast q).symm (τ, perp f x) k = 0 := fun j => by
            refine Eq.trans ?_ (sum_mul_perp f x j)
            rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fin.sum_univ_castSucc]
            simp [Frame.append, splitLast]
          simp only [Frame.smul_coe, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
          rw [Finset.sum_comm]
          simp [mul_assoc, ← Finset.mul_sum, h0]⟩

theorem frameCoord_smul (A : Matrix.orthogonalGroup ι ℝ) (f : Frame ι q) (x : Ambient ι q) :
    frameCoord (A • f) x = A.1.mulVec (frameCoord f x) := by
  ext i
  simp only [Matrix.mulVec, dotProduct, frameCoord, Frame.smul_coe, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

theorem mulVec_dotProduct (A : Matrix.orthogonalGroup ι ℝ) (c d : ι → ℝ) :
    A.1.mulVec c ⬝ᵥ A.1.mulVec d = c ⬝ᵥ d := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec,
    (Matrix.mem_orthogonalGroup_iff' ι ℝ).1 A.2, Matrix.one_mulVec]

theorem frameRadius_smul (A : Matrix.orthogonalGroup ι ℝ) (f : Frame ι q) (x : Ambient ι q) :
    frameRadius (A • f) x = frameRadius f x := by
  refine congrArg Real.sqrt ?_
  have e := mulVec_dotProduct A (frameCoord f x) (frameCoord f x)
  rw [← frameCoord_smul] at e
  simpa [dotProduct, sq] using e

theorem perp_smul (A : Matrix.orthogonalGroup ι ℝ) (f : Frame ι q) (x : Ambient ι q) :
    perp (A • f) x = perp f x := by
  ext k
  have e := mulVec_dotProduct A (frameCoord f x) fun l => f.1 l k
  rw [← frameCoord_smul] at e
  simp only [dotProduct, Matrix.mulVec] at e
  simp only [perp, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Frame.smul_coe]
  exact congrArg (x k - ·) e

theorem collapseVector_smul (A : Matrix.orthogonalGroup ι ℝ)
    (p : Frame ι q × OnePoint (Ambient ι q)) : collapseVector (A • p.1, p.2) = collapseVector p := by
  obtain ⟨f, x⟩ := p
  induction x using OnePoint.rec with
  | infty => rfl
  | coe x => simp only [collapseVector_coe, frameRadius_smul, perp_smul]

theorem rotatedPoint_rel_self {a : D.SpherePoint q} {g g' : S.group}
    (hp : S.Rotated (a, g)) (hp' : S.Rotated (a, g')) :
    (D.thomSetoid (q + 1)).r (S.rotatedPoint (a, g)) (S.rotatedPoint (a, g')) := by
  obtain ⟨e, f, v⟩ := a
  induction v using OnePoint.rec with
  | infty => exact Or.inl ⟨rfl, rfl⟩
  | coe x =>
    by_cases hr : frameRadius f x = 0
    · have : collapseVector (f, (x : OnePoint (Ambient ι q))) = ∞ := by
        rw [collapseVector_coe, hr]
        exact appendVector_collapse q _ _ (.inl (Set.projIcc_of_le_left _ (by norm_num)))
      exact Or.inl ⟨this, this⟩
    · refine Or.inr ⟨g' * (g : D.K)⁻¹, (S.mem_N _).2 ⟨mul_mem g'.2 (inv_mem g.2), fun j => ?_⟩, ?_⟩
      · have e1 : ∀ i, (D.ρ (g' : D.K)).1 S.last i = (D.ρ (g : D.K)).1 S.last i := fun i =>
          mul_left_cancel₀ hr ((hp' x rfl i).trans (hp x rfl i).symm)
        have h1 : (D.ρ (g : D.K) * D.ρ (g : D.K)⁻¹).1 S.last j = if S.last = j then 1 else 0 := by
          rw [← map_mul, mul_inv_cancel, map_one]
          simp [Matrix.one_apply]
        simp only [map_mul, Submonoid.coe_mul, Matrix.mul_apply] at h1 ⊢
        exact (Finset.sum_congr rfl fun i _ => by rw [e1]).trans h1
      · refine Subtype.ext (Prod.ext ?_ (Prod.ext ?_ rfl))
        · change (g' * (g : D.K)⁻¹) • (g : D.K) • e = (g' : D.K) • e
          rw [← mul_smul, inv_mul_cancel_right]
        · change D.ρ (g' * (g : D.K)⁻¹) • D.ρ (g : D.K) • f.append = D.ρ (g' : D.K) • f.append
          rw [← mul_smul, ← map_mul, inv_mul_cancel_right]

/-- If `g` rotates the translate of a point by `k`, then `g * k` rotates the point. -/
theorem rotated_mul {a : D.SpherePoint q} {k g : S.group}
    (h : S.Rotated (D.smulSpherePoint k a, g)) : S.Rotated (a, g * k) := by
  intro x hx j
  have h' : ∀ i, frameRadius a.2.1 x * (D.ρ (g : D.K)).1 S.last i =
      (D.ρ (k : D.K)).1.mulVec (frameCoord a.2.1 x) i := fun i => by
    rw [← frameCoord_smul, ← frameRadius_smul (D.ρ (k : D.K))]
    exact h x hx i
  calc frameRadius a.2.1 x * (D.ρ ((g * k : S.group) : D.K)).1 S.last j
      = ∑ i, (D.ρ (k : D.K)).1.mulVec (frameCoord a.2.1 x) i * (D.ρ (k : D.K)).1 i j := by
        simp only [Subgroup.coe_mul, map_mul, Submonoid.coe_mul, Matrix.mul_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by rw [← h', mul_assoc]
    _ = (Matrix.transpose (D.ρ (k : D.K)).1 * (D.ρ (k : D.K)).1).mulVec
          (frameCoord a.2.1 x) j := by
        rw [← Matrix.mulVec_mulVec, Matrix.mulVec, dotProduct]
        exact Finset.sum_congr rfl fun i _ => by rw [Matrix.transpose_apply, mul_comm]
    _ = frameCoord a.2.1 x j := by
        rw [(Matrix.mem_orthogonalGroup_iff' ι ℝ).1 (D.ρ (k : D.K)).2, Matrix.one_mulVec]

theorem rotatedPoint_mul (a : D.SpherePoint q) (k g : S.group) :
    S.rotatedPoint (D.smulSpherePoint k a, g) = S.rotatedPoint (a, g * k) := by
  refine Subtype.ext (Prod.ext ?_ (Prod.ext ?_ (collapseVector_smul _ _)))
  · exact (mul_smul (g : D.K) k a.1).symm
  · change D.ρ (g : D.K) • (D.ρ (k : D.K) • a.2.1).append = D.ρ ((g : D.K) * k) • a.2.1.append
    rw [Frame.append_smul, ← mul_smul, map_mul]

theorem rotatedPoint_rel {p p' : D.SpherePoint q × S.group}
    (hp : S.Rotated p) (hp' : S.Rotated p') (h : (S.sphereSetoid q).r p.1 p'.1) :
    (D.thomSetoid (q + 1)).r (S.rotatedPoint p) (S.rotatedPoint p') := by
  rcases h with ⟨ha, hb⟩ | ⟨k, hk, h⟩
  · exact Or.inl ⟨(congrArg (fun v => collapseVector (p.1.2.1, v)) ha).trans rfl,
      (congrArg (fun v => collapseVector (p'.1.2.1, v)) hb).trans rfl⟩
  obtain ⟨a, g⟩ := p
  obtain ⟨a', g'⟩ := p'
  obtain rfl : D.smulSpherePoint k a = a' := h
  rw [S.rotatedPoint_mul a ⟨k, hk⟩ g']
  exact S.rotatedPoint_rel_self hp (S.rotated_mul (k := ⟨k, hk⟩) hp')

/-- The collapse on classes. -/
def sphereClass : Quotient (S.sphereSetoid q) → D.ThomSpace (q + 1) :=
  Quotient.lift (fun a => Quotient.mk _ (S.rotatedPoint (a, (S.exists_rotated a).choose)))
    fun a b h => Quotient.sound
      (S.rotatedPoint_rel (S.exists_rotated a).choose_spec (S.exists_rotated b).choose_spec h)

theorem isClosed_rotated : IsClosed {p : D.SpherePoint q × S.group | S.Rotated p} := by
  let c : (UniversalSpace D.K × Frame ι q × Ambient ι q) × S.group → D.SpherePoint q × S.group :=
    Prod.map (Prod.map id (Prod.map id (↑))) id
  have hc : IsOpenEmbedding c :=
    (IsOpenEmbedding.id.prodMap
      (IsOpenEmbedding.id.prodMap OnePoint.isOpenEmbedding_coe)).prodMap IsOpenEmbedding.id
  have hU : IsOpen {z : (UniversalSpace D.K × Frame ι q × Ambient ι q) × S.group |
      ∃ j, frameRadius z.1.2.1 z.1.2.2 * (D.ρ (z.2 : D.K)).1 S.last j ≠
        frameCoord z.1.2.1 z.1.2.2 j} := by
    simp only [Set.ofPred_exists]
    refine isOpen_iUnion fun j => ?_
    have h2 : Continuous fun z : (UniversalSpace D.K × Frame ι q × Ambient ι q) × S.group =>
        (z.1.2.1, z.1.2.2) :=
      (continuous_snd.comp continuous_fst)
    exact isOpen_ne_fun ((continuous_frameRadius.comp h2).mul
      ((continuous_coord_ρ (D := D) S.last j).comp (continuous_subtype_val.comp continuous_snd)))
      ((continuous_frameCoord j).comp h2)
  have e : {p : D.SpherePoint q × S.group | S.Rotated p}ᶜ = c '' {z |
      ∃ j, frameRadius z.1.2.1 z.1.2.2 * (D.ρ (z.2 : D.K)).1 S.last j ≠
        frameCoord z.1.2.1 z.1.2.2 j} := by
    ext ⟨⟨u, f, v⟩, g⟩
    constructor
    · intro hp
      simp only [Rotated, Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall] at hp
      obtain ⟨x, hx, j, hj⟩ := hp
      exact ⟨((u, f, x), g), ⟨j, hj⟩, by simp [c, hx]⟩
    · rintro ⟨⟨⟨u', f', x⟩, g'⟩, ⟨j, hj⟩, h⟩
      simp only [c, Prod.map, id, Prod.mk.injEq] at h
      obtain ⟨⟨rfl, rfl, rfl⟩, rfl⟩ := h
      exact fun hp => hj (hp x rfl j)
  rw [← isOpen_compl_iff, e]
  exact hc.isOpenMap _ hU

theorem continuous_rotatedPoint : Continuous (S.rotatedPoint (q := q)) := by
  refine Continuous.subtype_mk ?_ _
  have hg : Continuous fun p : D.SpherePoint q × S.group => (p.2 : D.K) :=
    continuous_subtype_val.comp continuous_snd
  have hf : Continuous fun p : D.SpherePoint q × S.group => p.1.2.1.append :=
    Frame.continuous_append.comp (continuous_fst.comp (continuous_snd.comp continuous_fst))
  refine (hg.smul (continuous_fst.comp continuous_fst)).prodMk (Continuous.prodMk ?_
    (continuous_collapseVector.comp (continuous_snd.comp continuous_fst)))
  refine Continuous.subtype_mk (continuous_pi fun i => continuous_pi fun k => ?_) _
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  exact continuous_finsetSum _ fun l _ =>
    ((continuous_coord_ρ (D := D) i l).comp hg).mul ((Frame.continuous_coord l k).comp hf)

theorem continuous_sphereClass : Continuous (S.sphereClass (q := q)) := by
  have : CompactSpace S.group := isCompact_iff_compactSpace.1 S.isClosed_group.isCompact
  let π : {p : D.SpherePoint q × S.group // S.Rotated p} → D.SpherePoint q := fun p => p.1.1
  have hπ : IsQuotientMap π := by
    refine IsClosedMap.isQuotientMap ?_ (continuous_fst.comp continuous_subtype_val)
      fun a => ⟨⟨(a, (S.exists_rotated a).choose), (S.exists_rotated a).choose_spec⟩, rfl⟩
    exact isClosedMap_fst_of_compactSpace.comp S.isClosed_rotated.isClosedEmbedding_subtypeVal.isClosedMap
  refine isQuotientMap_quotient_mk'.continuous_iff.2 (hπ.continuous_iff.2 ?_)
  have e : (S.sphereClass ∘ Quotient.mk (S.sphereSetoid q)) ∘ π =
      fun p => Quotient.mk (D.thomSetoid (q + 1)) (S.rotatedPoint p.1) :=
    funext fun p => Quotient.sound
      (S.rotatedPoint_rel (S.exists_rotated p.1.1).choose_spec p.2 ((S.sphereSetoid q).iseqv.refl _))
  exact e ▸ continuous_quotient_mk'.comp (S.continuous_rotatedPoint.comp continuous_subtype_val)

theorem sphereClass_mk {a : D.SpherePoint q} {h : S.group} (hh : S.Rotated (a, h)) :
    S.sphereClass (Quotient.mk _ a) = Quotient.mk _ (S.rotatedPoint (a, h)) :=
  Quotient.sound (S.rotatedPoint_rel (S.exists_rotated a).choose_spec hh ((S.sphereSetoid q).iseqv.refl _))

/-- The collapse in each level. -/
def sphereAppLevel : ∀ n, C(S.SphereSpace n, D.madsenTillmann.space n)
  | 0 => ContinuousMap.const _ (D.basePoint 0)
  | _ + 1 => ⟨S.sphereClass, S.continuous_sphereClass⟩

/-- The Pontryagin–Thom collapse of the universal family of spheres: a point whose projection on
the frame has direction `u` and radius near one goes to the frame rotated to have `u` as `m`th
vector, with the radial and normal coordinates.


-/
def sphereMap : S.sphereSource ⟶ D.madsenTillmann where
  app := S.sphereAppLevel
  map_base n := by
    rcases n with _ | q
    · rfl
    · exact Quotient.sound (Or.inl ⟨rfl, rfl⟩)
  comm n t := by
    rcases n with _ | q
    · intro x
      refine Eq.trans (Quotient.sound (Or.inl ⟨rfl, rfl⟩) : _ = D.basePoint 1)
        (D.madsenTillmann.structureMap_collapse 0 t _ (.inr (.inr rfl))).symm
    · intro x
      induction (x : Quotient (S.sphereSetoid q)) using Quotient.inductionOn with
      | _ a =>
        obtain ⟨h, hh⟩ := S.exists_rotated a
        change S.sphereClass (Quotient.mk _ (D.suspendSpherePoint (t, a))) =
          D.suspendClass (t, S.sphereClass (Quotient.mk _ a))
        rw [S.sphereClass_mk hh]
        obtain ⟨e, f, v⟩ := a
        have key : collapseVector (f.raise, suspendVector q (t, v)) =
            suspendVector (q + 1) (t, collapseVector (f, v)) := by
          induction v using OnePoint.rec with
          | infty =>
            rw [suspendVector_collapse q t ∞ (.inr (.inr rfl)), collapseVector_infty,
              collapseVector_infty, suspendVector_collapse _ t ∞ (.inr (.inr rfl))]
          | coe x =>
            rw [collapseVector_coe, ← appendVector_suspendVector]
            rcases intervalChart_cases t with rfl | rfl | ⟨y, rfl⟩
            · rw [suspendVector_collapse q 0 _ (.inl rfl), suspendVector_collapse q 0 _ (.inl rfl),
                collapseVector_infty, appendVector_collapse _ _ ∞ (.inr (.inr rfl))]
            · rw [suspendVector_collapse q 1 _ (.inr (.inl rfl)),
                suspendVector_collapse q 1 _ (.inr (.inl rfl)),
                collapseVector_infty, appendVector_collapse _ _ ∞ (.inr (.inr rfl))]
            rw [suspendVector_chart, collapseVector_coe, suspendVector_chart]
            have hc : ∀ i, frameCoord f.raise ((splitFirst q).symm (y, x)) i = frameCoord f x i :=
              fun i => by
                simp [frameCoord, Frame.raise, splitFirst, Fintype.sum_sum_type, Fin.sum_univ_succ]
            have hr : frameRadius f.raise ((splitFirst q).symm (y, x)) = frameRadius f x := by
              simp [frameRadius, hc]
            have hp : perp f.raise ((splitFirst q).symm (y, x)) = (splitFirst q).symm (y, perp f x) := by
              ext (k | k)
              · simp only [perp, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, hc]
                simp [Frame.raise, splitFirst]
              · simp only [perp, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, hc]
                induction k using Fin.cases <;> simp [Frame.raise, splitFirst]
            rw [hr, hp]
        have hrot : S.Rotated (D.suspendSpherePoint (t, (e, f, v)), h) := by
          intro w hw j
          induction v using OnePoint.rec with
          | infty =>
            simp only [suspendSpherePoint] at hw
            rw [suspendVector_collapse q t ∞ (.inr (.inr rfl))] at hw
            exact absurd hw.symm (coe_ne_infty w)
          | coe x =>
            simp only [suspendSpherePoint] at hw
            rcases intervalChart_cases t with rfl | rfl | ⟨y, rfl⟩
            · rw [suspendVector_collapse q 0 _ (.inl rfl)] at hw
              exact absurd hw.symm (coe_ne_infty w)
            · rw [suspendVector_collapse q 1 _ (.inr (.inl rfl))] at hw
              exact absurd hw.symm (coe_ne_infty w)
            rw [suspendVector_chart] at hw
            obtain rfl := OnePoint.coe_injective hw
            simpa [suspendSpherePoint, frameRadius, frameCoord, Frame.raise, splitFirst,
              Fintype.sum_sum_type, Fin.sum_univ_succ] using hh x rfl j
        rw [S.sphereClass_mk hrot]
        refine congrArg (Quotient.mk _) (Subtype.ext (Prod.ext rfl (Prod.ext ?_ key)))
        change D.ρ (h : D.K) • f.raise.append = (D.ρ (h : D.K) • f.append).raise
        rw [Frame.append_raise, Frame.raise_smul]

theorem sphereSmulHom_comp_sphereMap (g : S.symmetries) :
    S.sphereSmulHom g ≫ S.sphereMap = S.sphereMap ≫ S.smulHom g := by
  refine Spectrum.Hom.ext (funext fun n => ContinuousMap.ext ?_)
  rcases n with _ | q
  · intro _; exact Quotient.sound (Or.inl ⟨rfl, rfl⟩)
  intro x
  induction (x : Quotient (S.sphereSetoid q)) using Quotient.inductionOn with
  | _ a =>
    obtain ⟨h, hh⟩ := S.exists_rotated a
    change S.sphereClass (Quotient.mk _ ((g : D.K) • a.1, D.ρ (g : D.K) • a.2.1, a.2.2)) =
      S.smulClass g (S.sphereClass (Quotient.mk _ a))
    rw [S.sphereClass_mk hh]
    let h' : S.group := ⟨(g : D.K) * h * (g : D.K)⁻¹, (g.2.1 h).2 h.2⟩
    have hrot : S.Rotated (((g : D.K) • a.1, D.ρ (g : D.K) • a.2.1, a.2.2), h') := by
      intro y hy j
      rw [frameRadius_smul, frameCoord_smul]
      have hinv : (D.ρ (g : D.K)⁻¹).1 = Matrix.transpose (D.ρ (g : D.K)).1 := by rw [map_inv]; rfl
      simp only [h', map_mul, Matrix.mul_apply, hinv, Matrix.transpose_apply, Submonoid.coe_mul,
        Matrix.mulVec, dotProduct,
        g.2.2, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true,
        Finset.mul_sum]
      exact Finset.sum_congr rfl fun l _ => by rw [← hh y hy l]; ring
    rw [S.sphereClass_mk hrot]
    refine congrArg (Quotient.mk _) (Subtype.ext (Prod.ext ?_ (Prod.ext ?_ ?_)))
    · change ((g : D.K) * h * (g : D.K)⁻¹) • (g : D.K) • a.1 = (g : D.K) • (h : D.K) • a.1
      rw [← mul_smul, ← mul_smul, inv_mul_cancel_right]
    · change D.ρ ((g : D.K) * h * (g : D.K)⁻¹) • (D.ρ (g : D.K) • a.2.1).append =
        D.ρ (g : D.K) • D.ρ (h : D.K) • a.2.1.append
      rw [Frame.append_smul, ← mul_smul, ← mul_smul, ← map_mul, inv_mul_cancel_right, map_mul]
    · exact collapseVector_smul _ _

variable {Q : Type} [Group Q] [Finite Q] (r : Q →* S.symmetries)

/-- The source of the family of spheres with the action through the symmetries `r`. -/
def borelSource : BorelSpectrum Q where
  V := S.sphereSource
  ρ := S.sphereAction.comp r

/-- The Madsen–Tillmann spectrum of `N` with the action through the symmetries `r`. -/
def borelTarget : BorelSpectrum Q where
  V := D.madsenTillmann
  ρ := S.targetAction.comp r

/-- The equivariant collapse of the universal family of spheres. -/
def borelSphereMap : S.borelSource r ⟶ S.borelTarget r where
  hom := S.sphereMap
  comm x := S.sphereSmulHom_comp_sphereMap (r x)

end SphereFibration

end ThomDatum

end StableHomotopy

end Canon

end
