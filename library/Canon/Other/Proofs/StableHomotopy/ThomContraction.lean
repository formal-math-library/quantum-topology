import Canon.Other.Proofs.StableHomotopy.ThomMap

/-!
# Splitting off a frame vector as a loop coordinate

If every matrix of `N` fixes one coordinate, the orthogonal complement of the remaining frame
vectors is the complement of the whole frame and the line of that frame vector. The line is read as
a loop coordinate, giving an equivariant map to `E^γ`, `E` the spectrum of the smaller frame.
-/

noncomputable section

namespace Canon

namespace StableHomotopy

open CategoryTheory OnePoint Topology Filter Set
open scoped unitInterval

theorem intervalChart_neg (x : ℝ) : intervalChart (-x) = σ (intervalChart x) := by
  have h : ∀ y : ℝ, (orderIsoIooNegOneOne ℝ y : ℝ) = y / (1 + |y|) := fun y => by
    unfold orderIsoIooNegOneOne
    rfl
  refine Subtype.ext ?_
  simp only [intervalChart, unitInterval.coe_symm_eq, h, abs_neg]
  ring

variable {ι ι' : Type} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι']

/-- A contraction of data: the coordinates of `D` are those of `D'` and one special coordinate,
and a continuous homomorphism maps `N` into `N` so that on `N` a matrix is that of the image plus
the identity on the special line. It is an auxiliary datum, from which `spectrumMap` is formed.

-/
structure ThomDatum.Contraction (D : ThomDatum ι) (D' : ThomDatum ι') where
  /-- The inclusion of the coordinates that stay. -/
  coord : ι' ↪ ι
  /-- The coordinate that becomes the loop coordinate. -/
  special : ι
  coord_ne : ∀ i, coord i ≠ special
  exists_coord : ∀ a, a ≠ special → ∃ i, coord i = a
  /-- The homomorphism. -/
  hom : D.K →* D'.K
  continuous_hom : Continuous hom
  mem_N : ∀ n ∈ D.N, hom n ∈ D'.N
  extendsMatrix : ∀ n ∈ D.N, ExtendsMatrix coord (D'.ρ (hom n)).1 (D.ρ n).1

namespace ThomDatum.Contraction

variable {D : ThomDatum ι} {D' : ThomDatum ι'} (C : D.Contraction D') {q : ℕ}

/-- The underlying map of the bijection of ambient coordinates. -/
def ambientFun (q : ℕ) : ι' ⊕ Fin (1 + q) → ι ⊕ Fin q :=
  Sum.elim (fun i => Sum.inl (C.coord i))
    fun k => if h : (k : ℕ) < q then Sum.inr ⟨k, h⟩ else Sum.inl C.special

theorem ambientFun_bijective (q : ℕ) : Function.Bijective (C.ambientFun q) := by
  refine ⟨?_, ?_⟩
  · rintro (i | k) (j | l) h <;> simp only [ambientFun, Sum.elim_inl, Sum.elim_inr] at h
    · simpa using h
    · split_ifs at h with hl
      exact absurd (Sum.inl.inj h) (C.coord_ne i)
    · split_ifs at h with hk
      exact absurd (Sum.inl.inj h).symm (C.coord_ne j)
    · split_ifs at h with hk hl hl
      · exact congrArg Sum.inr (Fin.ext (Fin.mk.inj (Sum.inr.inj h)))
      · exact congrArg Sum.inr (Fin.ext (by omega))
  · rintro (a | k)
    · by_cases ha : a = C.special
      · exact ⟨Sum.inr ⟨q, by omega⟩, by simp [ambientFun, ha]⟩
      · obtain ⟨i, rfl⟩ := C.exists_coord a ha
        exact ⟨Sum.inl i, rfl⟩
    · exact ⟨Sum.inr ⟨k, by omega⟩, by simp [ambientFun]⟩

theorem sum_ambientFun (q : ℕ) (g : ι ⊕ Fin q → ℝ) :
    ∑ k, g (C.ambientFun q k) = ∑ k, g k :=
  Fintype.sum_bijective _ (C.ambientFun_bijective q) _ _ fun _ => rfl

/-- The frame of the coordinates that stay. -/
def frame (f : Frame ι q) : Frame ι' (1 + q) :=
  ⟨fun i k => f.1 (C.coord i) (C.ambientFun q k), fun i j =>
    (C.sum_ambientFun q fun k => f.1 (C.coord i) k * f.1 (C.coord j) k).trans
      (by simp [f.sum_mul, -Fintype.sum_sum_type, C.coord.injective.eq_iff])⟩

theorem continuous_frame : Continuous (C.frame : Frame ι q → Frame ι' (1 + q)) :=
  Continuous.subtype_mk (continuous_pi fun i => continuous_pi fun _ =>
    Frame.continuous_coord (C.coord i) _) _

/-- A loop parameter, a frame, and a point of the compactified complement of the frame. -/
abbrev Source (ι : Type) [Fintype ι] [DecidableEq ι] (q : ℕ) :=
  {p : I × Frame ι q × OnePoint (Ambient ι q) //
    ∀ w : Ambient ι q, p.2.2 = (w : OnePoint (Ambient ι q)) → ∀ i, ∑ k, p.2.1.1 i k * w k = 0}

/-- The finite points with loop parameter in the open interval. -/
abbrev Chart (ι : Type) [Fintype ι] [DecidableEq ι] (q : ℕ) :=
  {x : ℝ × Frame ι q × Ambient ι q // ∀ i, ∑ k, x.2.1.1 i k * x.2.2 k = 0}

/-- The inclusion of the finite points. -/
def chart (x : Chart ι q) : Source ι q :=
  ⟨(intervalChart x.1.1, x.1.2.1, (x.1.2.2 : OnePoint (Ambient ι q))), fun _ hw => by
    obtain rfl := OnePoint.coe_injective hw
    exact x.2⟩

theorem isOpenEmbedding_chart : IsOpenEmbedding (chart : Chart ι q → Source ι q) := by
  have h : IsOpenEmbedding fun x : ℝ × Frame ι q × Ambient ι q =>
      (intervalChart x.1, x.2.1, (x.2.2 : OnePoint (Ambient ι q))) :=
    isOpenEmbedding_intervalChart.prodMap
      (IsOpenEmbedding.id.prodMap OnePoint.isOpenEmbedding_coe)
  refine ⟨IsEmbedding.of_comp ?_ continuous_subtype_val
    (h.isEmbedding.comp IsEmbedding.subtypeVal), ?_⟩
  · exact (h.continuous.comp continuous_subtype_val).subtype_mk _
  · have e : Set.range (chart : Chart ι q → Source ι q) = Subtype.val ⁻¹' Set.range
        (fun x : ℝ × Frame ι q × Ambient ι q =>
          (intervalChart x.1, x.2.1, (x.2.2 : OnePoint (Ambient ι q)))) := by
      ext p
      refine ⟨fun ⟨x, hx⟩ => ⟨x.1, congrArg Subtype.val hx⟩, fun ⟨x, hx⟩ => ?_⟩
      refine ⟨⟨x, fun i => ?_⟩, Subtype.ext hx⟩
      have h1 : p.1.2.1 = x.2.1 := (congrArg (fun z => z.2.1) hx).symm
      rw [← h1]
      exact p.2 x.2.2 (congrArg (fun z => z.2.2) hx).symm i
    rw [e]
    exact h.isOpen_range.preimage continuous_subtype_val

/-- The vector `v + x f_s` in the new coordinates. -/
def combine (x : Chart ι q) : Ambient ι' (1 + q) := fun k =>
  x.1.2.2 (C.ambientFun q k) + x.1.1 * x.1.2.1.1 C.special (C.ambientFun q k)

theorem sum_combine_special (x : Chart ι q) :
    ∑ k, C.combine x k * x.1.2.1.1 C.special (C.ambientFun q k) = x.1.1 := by
  refine (C.sum_ambientFun q fun k =>
    (x.1.2.2 k + x.1.1 * x.1.2.1.1 C.special k) * x.1.2.1.1 C.special k).trans ?_
  simp only [add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum, Frame.sum_mul]
  simp [mul_comm (x.1.2.2 _), x.2, -Fintype.sum_sum_type]

theorem sum_frame_combine (x : Chart ι q) (i : ι') :
    ∑ k, (C.frame x.1.2.1).1 i k * C.combine x k = 0 := by
  refine (C.sum_ambientFun q fun k => x.1.2.1.1 (C.coord i) k *
    (x.1.2.2 k + x.1.1 * x.1.2.1.1 C.special k)).trans ?_
  simp only [mul_add, Finset.sum_add_distrib, x.2, zero_add, mul_left_comm _ x.1.1,
    ← Finset.mul_sum, Frame.sum_mul, if_neg (C.coord_ne i), mul_zero]

theorem continuous_frame_entry (i : ι) (k : ι ⊕ Fin q) :
    Continuous fun z : ℝ × Frame ι q × Ambient ι q => z.2.1.1 i k :=
  (Frame.continuous_coord i k).comp (continuous_fst.comp continuous_snd)

theorem continuous_combine : Continuous (C.combine : Chart ι q → _) := by
  refine continuous_pi fun k => ?_
  have h1 : Continuous fun z : ℝ × Frame ι q × Ambient ι q => z.2.2 (C.ambientFun q k) :=
    (continuous_apply _).comp (continuous_snd.comp continuous_snd)
  have h2 : Continuous fun z : ℝ × Frame ι q × Ambient ι q =>
      z.1 * z.2.1.1 C.special (C.ambientFun q k) :=
    continuous_fst.mul (continuous_frame_entry C.special _)
  exact (h1.add h2).comp continuous_subtype_val

theorem isCompact_frame (ι : Type) [Fintype ι] [DecidableEq ι] (q : ℕ) :
    CompactSpace (Frame ι q) := by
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

theorem tendsto_combine :
    Tendsto (C.combine : Chart ι q → _) (coclosedCompact (Chart ι q))
      (coclosedCompact (Ambient ι' (1 + q))) := by
  rw [coclosedCompact_eq_cocompact, coclosedCompact_eq_cocompact]
  refine (hasBasis_cocompact.tendsto_iff hasBasis_cocompact).2 fun K hK => ?_
  have := isCompact_frame ι q
  let inv : Frame ι q × Ambient ι' (1 + q) → ℝ × Frame ι q × Ambient ι q := fun z =>
    (∑ k, z.2 k * z.1.1 C.special (C.ambientFun q k), z.1, fun a =>
      z.2 ((Equiv.ofBijective _ (C.ambientFun_bijective q)).symm a) -
        (∑ k, z.2 k * z.1.1 C.special (C.ambientFun q k)) * z.1.1 C.special a)
  have hinv : Continuous inv := by
    have h1 : Continuous fun z : Frame ι q × Ambient ι' (1 + q) =>
        ∑ k, z.2 k * z.1.1 C.special (C.ambientFun q k) :=
      continuous_finsetSum _ fun k _ => ((continuous_apply k).comp continuous_snd).mul
        ((Frame.continuous_coord _ _).comp continuous_fst)
    exact h1.prodMk (continuous_fst.prodMk (continuous_pi fun a =>
      ((continuous_apply _).comp continuous_snd).sub
        (h1.mul ((Frame.continuous_coord _ _).comp continuous_fst))))
  have hS : IsClosed {x : ℝ × Frame ι q × Ambient ι q |
      ∀ i, ∑ k, x.2.1.1 i k * x.2.2 k = 0} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun i => isClosed_eq (continuous_finsetSum _ fun k _ =>
      (continuous_frame_entry i k).mul
        ((continuous_apply k).comp (continuous_snd.comp continuous_snd))) continuous_const
  refine ⟨(C.combine : Chart ι q → _) ⁻¹' K, ?_, fun x hx => hx⟩
  rw [Subtype.isCompact_iff]
  have hcl : IsClosed (Subtype.val '' ((C.combine : Chart ι q → _) ⁻¹' K)) :=
    hS.isClosedEmbedding_subtypeVal.isClosedMap _ (hK.isClosed.preimage C.continuous_combine)
  refine ((isCompact_univ.prod hK).image hinv).of_isClosed_subset hcl ?_
  rintro _ ⟨x, hx, rfl⟩
  refine ⟨(x.1.2.1, C.combine x), ⟨mem_univ _, hx⟩, ?_⟩
  simp only [inv, C.sum_combine_special]
  refine Prod.ext rfl (Prod.ext rfl (funext fun a => ?_))
  obtain ⟨k, rfl⟩ := (Equiv.ofBijective _ (C.ambientFun_bijective q)).surjective a
  simp [combine]

/-- The vector of the contraction. -/
def loopVector : Source ι q → OnePoint (Ambient ι' (1 + q)) :=
  OnePoint.map C.combine ∘ collapseMap chart

theorem continuous_loopVector : Continuous (C.loopVector : Source ι q → _) :=
  (OnePoint.continuous_map C.continuous_combine C.tendsto_combine).comp
    (continuous_collapseMap isOpenEmbedding_chart)

theorem loopVector_chart (x : Chart ι q) : C.loopVector (chart x) = (C.combine x : OnePoint _) := by
  simp [loopVector, collapseMap, isOpenEmbedding_chart.injective.extend_apply]

theorem loopVector_of_notMem {p : Source ι q}
    (h : p ∉ Set.range (chart : Chart ι q → Source ι q)) : C.loopVector p = ∞ := by
  simp [loopVector, collapseMap, Function.extend_apply' _ _ _ h]

theorem intervalChart_ne_endpoint (x : ℝ) : intervalChart x ≠ 0 ∧ intervalChart x ≠ 1 := by
  constructor <;> intro h <;> have h' := congrArg Subtype.val h <;>
    simp only [intervalChart, Set.Icc.coe_zero, Set.Icc.coe_one] at h'
  · linarith [(orderIsoIooNegOneOne ℝ x).2.1]
  · linarith [(orderIsoIooNegOneOne ℝ x).2.2]

theorem loopVector_collapse (p : Source ι q) (h : p.1.1 = 0 ∨ p.1.1 = 1 ∨ p.1.2.2 = ∞) :
    C.loopVector p = ∞ := by
  refine C.loopVector_of_notMem ?_
  rintro ⟨x, rfl⟩
  rcases h with h | h | h
  · exact (intervalChart_ne_endpoint _).1 h
  · exact (intervalChart_ne_endpoint _).2 h
  · exact coe_ne_infty _ h

/-- The source point of a point and a loop parameter. -/
def source (z : D.Point q × I) : Source ι q := ⟨(z.2, z.1.1.2.1, z.1.1.2.2), z.1.2⟩

/-- The contracted point at a loop parameter. -/
def point (z : D.Point q × I) : D'.Point (1 + q) :=
  ⟨(UniversalSpace.map C.hom z.1.1.1, C.frame z.1.1.2.1, C.loopVector (source z)), fun w hw i => by
    by_cases h : source z ∈ Set.range (chart : Chart ι q → Source ι q)
    · obtain ⟨x, hx⟩ := h
      rw [← hx, C.loopVector_chart] at hw
      obtain rfl := OnePoint.coe_injective hw
      have hf : x.1.2.1 = z.1.1.2.1 := congrArg (fun p : Source ι q => p.1.2.1) hx
      simpa [hf] using C.sum_frame_combine x i
    · rw [C.loopVector_of_notMem h] at hw
      exact absurd hw.symm (coe_ne_infty w)⟩

theorem continuous_point : Continuous (C.point (q := q)) := by
  have hs : Continuous (source : D.Point q × I → Source ι q) :=
    Continuous.subtype_mk (continuous_snd.prodMk
      (((continuous_fst.comp continuous_snd).comp continuous_subtype_val).comp continuous_fst |>.prodMk
        (((continuous_snd.comp continuous_snd).comp continuous_subtype_val).comp continuous_fst))) _
  exact Continuous.subtype_mk
    ((((UniversalSpace.continuous_map C.continuous_hom).comp
        (continuous_fst.comp continuous_subtype_val)).comp continuous_fst).prodMk
      (((C.continuous_frame.comp
          ((continuous_fst.comp continuous_snd).comp continuous_subtype_val)).comp
            continuous_fst).prodMk
        (C.continuous_loopVector.comp hs))) _

/-- An element over `A ⊕ ε`, with `A` the matrix of its image. -/
def Scales (g : D.K) (ε : ℤˣ) : Prop :=
  (∀ i j, (D.ρ g).1 (C.coord i) (C.coord j) = (D'.ρ (C.hom g)).1 i j) ∧
    ∀ a, (D.ρ g).1 C.special a = (if C.special = a then ((ε : ℤ) : ℝ) else 0) ∧
      (D.ρ g).1 a C.special = if C.special = a then ((ε : ℤ) : ℝ) else 0

theorem scales_of_mem {n : D.K} (hn : n ∈ D.N) : C.Scales n 1 := by
  obtain ⟨h1, h2⟩ := C.extendsMatrix n hn
  have hs : C.special ∉ Set.range C.coord := fun ⟨i, hi⟩ => C.coord_ne i hi
  exact ⟨h1, fun a => ⟨by simp [h2 _ a (Or.inl hs)], by simp [h2 a _ (Or.inr hs), eq_comm]⟩⟩

theorem smul_special {g : D.K} {ε : ℤˣ} (h : C.Scales g ε) (f : Frame ι q) :
    (D.ρ g • f).1 C.special = ((ε : ℤ) : ℝ) • f.1 C.special := by
  ext k
  rw [Frame.smul_coe, Finset.sum_apply,
    Finset.sum_eq_single C.special (fun c _ hc => by simp [(h.2 c).1, Ne.symm hc]) (by simp)]
  simp [(h.2 C.special).1]

theorem frame_smul {g : D.K} {ε : ℤˣ} (h : C.Scales g ε) (f : Frame ι q) :
    C.frame (D.ρ g • f) = D'.ρ (C.hom g) • C.frame f := by
  refine Subtype.ext (funext fun i => funext fun k => ?_)
  simp only [frame, Frame.smul_coe, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  refine (Fintype.sum_of_injective C.coord C.coord.injective _ _ (fun a ha => ?_) fun j => ?_).symm
  · have : a = C.special := by
      by_contra hne
      obtain ⟨j, hj⟩ := C.exists_coord a hne
      exact ha ⟨j, hj⟩
    subst this
    rw [(h.2 _).2, if_neg (C.coord_ne i).symm, zero_mul]
  · rw [h.1]

/-- The loop parameter corresponding to a sign. -/
def turn (ε : ℤˣ) (t : I) : I := if ε = 1 then t else σ t

theorem loopVector_smul {g : D.K} {ε : ℤˣ} (h : C.Scales g ε) (a : D.Point q) (t : I) :
    C.loopVector (source (g • a, t)) = C.loopVector (source (a, turn ε t)) := by
  have key : ∀ x : Chart ι q, chart x = source (a, turn ε t) →
      C.loopVector (source (g • a, t)) = (C.combine x : OnePoint _) := by
    intro x hx
    have hv : a.1.2.2 = (x.1.2.2 : OnePoint _) := (congrArg (fun p => p.1.2.2) hx).symm
    have hf : x.1.2.1 = a.1.2.1 := congrArg (fun p : Source ι q => p.1.2.1) hx
    have ht : intervalChart x.1.1 = turn ε t := congrArg (fun p : Source ι q => p.1.1) hx
    let y : Chart ι q := ⟨(((ε : ℤ) : ℝ) * x.1.1, D.ρ g • a.1.2.1, x.1.2.2),
      fun i => (g • a).2 x.1.2.2 hv i⟩
    have hy : chart y = source (g • a, t) := by
      refine Subtype.ext (Prod.ext ?_ (Prod.ext rfl hv.symm))
      rcases Int.units_eq_one_or ε with rfl | rfl
      · simpa [turn, chart, source, y] using ht
      · simp only [turn, show ((-1 : ℤˣ) = 1) = False by decide, if_false] at ht
        show intervalChart ((((-1 : ℤˣ) : ℤ) : ℝ) * x.1.1) = t
        simp [intervalChart_neg, ht]
    rw [← hy, C.loopVector_chart, OnePoint.coe_eq_coe]
    funext k
    simp only [combine, y, C.smul_special h, Pi.smul_apply, smul_eq_mul, hf]
    rcases Int.units_eq_one_or ε with rfl | rfl <;> simp
  by_cases hr : source (a, turn ε t) ∈ Set.range (chart : Chart ι q → Source ι q)
  · obtain ⟨x, hx⟩ := hr
    rw [key x hx, ← hx, C.loopVector_chart]
  · rw [C.loopVector_of_notMem hr, C.loopVector_of_notMem]
    rintro ⟨y, hy⟩
    have hv : a.1.2.2 = (y.1.2.2 : OnePoint _) := (congrArg (fun p => p.1.2.2) hy).symm
    refine hr ⟨⟨(((ε : ℤ) : ℝ) * y.1.1, a.1.2.1, y.1.2.2), a.2 _ hv⟩,
      Subtype.ext (Prod.ext ?_ (Prod.ext rfl hv.symm))⟩
    have ht : intervalChart y.1.1 = t := congrArg (fun p : Source ι q => p.1.1) hy
    rcases Int.units_eq_one_or ε with rfl | rfl
    · simpa [turn, source, chart] using ht
    · simp [chart, turn, source, intervalChart_neg, ht, show (-1 : ℤˣ) ≠ 1 by decide]

theorem point_smul {g : D.K} {ε : ℤˣ} (h : C.Scales g ε) (a : D.Point q) (t : I) :
    C.point (g • a, t) = C.hom g • C.point (a, turn ε t) :=
  Subtype.ext (Prod.ext (UniversalSpace.map_smul C.hom g a.1.1)
    (Prod.ext (C.frame_smul h a.1.2.1) (C.loopVector_smul h a t)))

/-- The class of the contracted point, as a function of a class and the loop parameter. -/
def pointClass (z : D.ThomSpace q × I) : D'.ThomSpace (1 + q) :=
  Quotient.lift (fun a => Quotient.mk _ (C.point (a, z.2))) (fun a b hab => by
    rcases hab with ⟨ha, hb⟩ | ⟨n, hn, rfl⟩
    · exact Quotient.sound (Or.inl ⟨C.loopVector_collapse _ (Or.inr (Or.inr ha)),
        C.loopVector_collapse _ (Or.inr (Or.inr hb))⟩)
    · refine Quotient.sound (Or.inr ⟨C.hom n, C.mem_N n hn, ?_⟩)
      rw [C.point_smul (C.scales_of_mem hn)]
      simp [turn]) z.1

theorem continuous_pointClass : Continuous (C.pointClass (q := q)) :=
  isQuotientMap_quotient_mk'.continuous_lift_prod_left (g := C.pointClass)
    (continuous_quotient_mk'.comp C.continuous_point)

theorem pointClass_eq_base (z : D.ThomSpace q × I) (h : z.2 = 0 ∨ z.2 = 1) :
    C.pointClass z = D'.basePoint (1 + q) := by
  obtain ⟨x, t⟩ := z
  induction x using Quotient.inductionOn with
  | _ a => exact Quotient.sound (Or.inl ⟨C.loopVector_collapse _ (h.imp id Or.inl), rfl⟩)

/-- The loop of a class. -/
def loopClass (x : D.ThomSpace q) : Path (D'.basePoint (1 + q)) (D'.basePoint (1 + q)) where
  toFun t := C.pointClass (x, t)
  continuous_toFun := C.continuous_pointClass.comp (continuous_const.prodMk continuous_id)
  source' := C.pointClass_eq_base _ (Or.inl rfl)
  target' := C.pointClass_eq_base _ (Or.inr rfl)

theorem raise_frame (f : Frame ι q) (i : ι') (k : ι' ⊕ Fin ((1 + q) + 1)) :
    (C.frame f).raise.1 i k = (C.frame f.raise).1 i k := by
  rcases k with a | a
  · simp [frame, Frame.raise, ambientFun]
  · induction a using Fin.cases with
    | zero => simp [frame, Frame.raise, ambientFun]
    | succ b =>
      by_cases hb : (b : ℕ) < q
      · simp [frame, Frame.raise, ambientFun, hb]
        rw [show (⟨(b : ℕ) + 1, _⟩ : Fin (q + 1)) = Fin.succ ⟨b, hb⟩ from rfl, Fin.cons_succ]
        rfl
      · simp [frame, Frame.raise, ambientFun, hb]

theorem point_suspendPoint (s t : I) (a : D.Point q) :
    C.point (D.suspendPoint (s, a), t) = D'.suspendPoint (s, C.point (a, t)) := by
  refine Subtype.ext (Prod.ext rfl (Prod.ext
    (Subtype.ext (funext fun i => funext fun k => (C.raise_frame a.1.2.1 i k).symm)) ?_))
  change C.loopVector (source (D.suspendPoint (s, a), t)) =
    suspendVector (1 + q) (s, C.loopVector (source (a, t)))
  by_cases h : source (a, t) ∈ Set.range (chart : Chart ι q → Source ι q)
  · obtain ⟨x, hx⟩ := h
    have hv : a.1.2.2 = (x.1.2.2 : OnePoint _) := (congrArg (fun p => p.1.2.2) hx).symm
    have hf : x.1.2.1 = a.1.2.1 := congrArg (fun p : Source ι q => p.1.2.1) hx
    have ht : intervalChart x.1.1 = t := congrArg (fun p : Source ι q => p.1.1) hx
    rw [← hx, C.loopVector_chart]
    by_cases hs : ∃ y, intervalChart y = s
    · obtain ⟨y, rfl⟩ := hs
      have hsv : suspendVector q (intervalChart y, a.1.2.2) =
          (((splitFirst q).symm (y, x.1.2.2) : Ambient ι (q + 1)) : OnePoint _) := by
        rw [hv, show (intervalChart y, (x.1.2.2 : OnePoint (Ambient ι q))) =
          suspensionChart q ((splitFirst q).symm (y, x.1.2.2)) by simp [suspensionChart]]
        unfold suspendVector collapseMap
        exact (isOpenEmbedding_suspensionChart q).injective.extend_apply _ _ _
      let z : Chart ι (q + 1) := ⟨(x.1.1, a.1.2.1.raise, (splitFirst q).symm (y, x.1.2.2)),
        (D.suspendPoint (intervalChart y, a)).2 _ hsv⟩
      have hz : chart z = source (D.suspendPoint (intervalChart y, a), t) :=
        Subtype.ext (Prod.ext ht (Prod.ext rfl hsv.symm))
      rw [← hz]
      refine (C.loopVector_chart z).trans ?_
      rw [show (intervalChart y, (C.combine x : OnePoint (Ambient ι' (1 + q)))) =
          suspensionChart (1 + q) ((splitFirst (1 + q)).symm (y, C.combine x)) by
            simp [suspensionChart],
        suspendVector, collapseMap, (isOpenEmbedding_suspensionChart _).injective.extend_apply]
      refine congrArg _ (funext fun k => ?_)
      have hr : ∀ i k', (C.frame a.1.2.1.raise).1 i k' = (C.frame a.1.2.1).raise.1 i k' :=
        fun i k' => (C.raise_frame a.1.2.1 i k').symm
      rcases k with b | b
      · simp [combine, z, hf, splitFirst, ambientFun, Frame.raise]
      · induction b using Fin.cases with
        | zero =>
          simp [combine, z, splitFirst, ambientFun, Frame.raise]
        | succ b =>
          by_cases hb : (b : ℕ) < q
          · simp [combine, z, hf, splitFirst, ambientFun, Frame.raise, hb]
            rw [show (⟨(b : ℕ) + 1, _⟩ : Fin (q + 1)) = Fin.succ ⟨b, hb⟩ from rfl, Fin.cons_succ,
              Fin.cons_succ]
            rfl
          · simp [combine, z, hf, splitFirst, ambientFun, Frame.raise, hb]
    · have h1 : suspendVector q (s, a.1.2.2) = ∞ := by
        unfold suspendVector collapseMap
        refine (Function.extend_apply' _ _ _ ?_).trans rfl
        rintro ⟨w, hw⟩
        exact hs ⟨_, congrArg Prod.fst hw⟩
      rw [C.loopVector_collapse _ (Or.inr (Or.inr h1))]
      symm
      unfold suspendVector collapseMap
      refine (Function.extend_apply' _ _ _ ?_).trans rfl
      rintro ⟨w, hw⟩
      exact hs ⟨_, congrArg Prod.fst hw⟩
  · rw [C.loopVector_of_notMem h, suspendVector_collapse _ _ _ (Or.inr (Or.inr rfl)),
      C.loopVector_of_notMem]
    rintro ⟨z, hz⟩
    have ht : intervalChart z.1.1 = t := congrArg (fun p : Source ι (q + 1) => p.1.1) hz
    induction hv : a.1.2.2 using OnePoint.rec with
    | infty =>
      refine coe_ne_infty z.1.2.2 ((congrArg (fun p => p.1.2.2) hz).trans ?_)
      exact suspendVector_collapse _ _ _ (Or.inr (Or.inr hv))
    | coe v => exact h ⟨⟨(z.1.1, a.1.2.1, v), a.2 v hv⟩,
        Subtype.ext (Prod.ext ht (Prod.ext rfl hv.symm))⟩

/-- The contraction, as a map to the loop spectrum of the shift. It is an auxiliary map: on the
Thom spectra a line summand that `N` fixes becomes one loop coordinate and one shift.


-/
def spectrumMap : D.madsenTillmann ⟶ (D'.madsenTillmann.shift 1).loop where
  app _ := ⟨C.loopClass, Path.continuous_uncurry_iff.1 C.continuous_pointClass⟩
  map_base q := Path.ext (funext fun t =>
    Quotient.sound (Or.inl ⟨C.loopVector_collapse _ (Or.inr (Or.inr rfl)), rfl⟩))
  comm q s x := by
    induction x using Quotient.inductionOn with
    | _ a =>
      exact Path.ext (funext fun t => congrArg (Quotient.mk _) (C.point_suspendPoint s t a))

variable {κ κ' : Type} [Fintype κ] [DecidableEq κ] [Fintype κ'] [DecidableEq κ']
  {E : ThomDatum κ} {E' : ThomDatum κ'}

/-- The contraction is natural for maps that respect the special coordinates. -/
theorem spectrumMap_natural (B : E.Contraction E') (F : D.Map E) (G : D'.Map E')
    (hs : F.coord C.special = B.special) (hc : ∀ i, F.coord (C.coord i) = B.coord (G.coord i))
    (hh : ∀ g, B.hom (F.hom g) = G.hom (C.hom g)) :
    F.spectrumMap ≫ B.spectrumMap =
      C.spectrumMap ≫ Spectrum.loopMap (Spectrum.shiftMap G.spectrumMap 1) := by
  refine Spectrum.Hom.ext (funext fun q => ContinuousMap.ext fun x => ?_)
  induction x using Quotient.inductionOn with
  | _ a =>
    refine Path.ext (funext fun t => congrArg (Quotient.mk _) ?_)
    have hmap : ∀ (b : κ) (i : κ'), B.coord i = b → (∃ j, F.coord j = b) → ∃ l, G.coord l = i := by
      rintro b i hi ⟨j, rfl⟩
      obtain ⟨l, rfl⟩ := C.exists_coord j fun e => B.coord_ne i (by rw [hi, e, hs])
      exact ⟨l, B.coord.injective ((hc l).symm.trans hi.symm)⟩
    have hvec : ∀ (w : Ambient ι q) (k : κ' ⊕ Fin (1 + q)),
        pushVector F.coord w (B.ambientFun q k) =
          pushVector G.coord (fun l => w (C.ambientFun q l)) k := by
      intro w k
      rcases k with i | j
      · by_cases hi : ∃ l, G.coord l = i
        · obtain ⟨l, rfl⟩ := hi
          simp only [ambientFun, Sum.elim_inl, ← hc]
          simp [pushVector, F.coord.injective.extend_apply, G.coord.injective.extend_apply]
        · have h : ¬∃ j, F.coord j = B.coord i := fun h => hi (hmap _ i rfl h)
          simp [pushVector, ambientFun, Function.extend_apply' _ _ _ hi,
            Function.extend_apply' _ _ _ h]
      · by_cases hj : (j : ℕ) < q
        · simp [pushVector, ambientFun, hj]
        · simp [pushVector, ambientFun, hj, ← hs, F.coord.injective.extend_apply]
    refine Subtype.ext (Prod.ext ?_ (Prod.ext (Subtype.ext (funext fun i => funext fun k => ?_)) ?_))
    · refine (UniversalSpace.map_map F.hom B.hom a.1.1).trans ?_
      refine Eq.trans ?_ (UniversalSpace.map_map C.hom G.hom a.1.1).symm
      rw [show B.hom ∘ F.hom = G.hom ∘ C.hom from funext hh]
    · change (Frame.complete F.coord a.1.2.1).1 (B.coord i) (B.ambientFun q k) =
        (Frame.complete G.coord (C.frame a.1.2.1)).1 i k
      simp only [Frame.complete]
      by_cases hi : ∃ l, G.coord l = i
      · obtain ⟨l, rfl⟩ := hi
        rw [← hc, F.coord.injective.extend_apply, G.coord.injective.extend_apply, hvec]
        rfl
      · have h : ¬∃ j, F.coord j = B.coord i := fun h => hi (hmap _ i rfl h)
        rw [Function.extend_apply' _ _ _ h, Function.extend_apply' _ _ _ hi]
        rcases k with d | d
        · simp [ambientFun, B.coord.injective.eq_iff]
        · by_cases hd : (d : ℕ) < q
          · simp [ambientFun, hd]
          · simp [ambientFun, hd, B.coord_ne i]
    · change B.loopVector (source (F.point a, t)) =
        OnePoint.map (pushVector G.coord) (C.loopVector (source (a, t)))
      have hgraph : ∀ x : Chart ι q, chart x = source (a, t) →
          B.loopVector (source (F.point a, t)) =
            (pushVector G.coord (C.combine x) : OnePoint _) := by
        intro x hx
        have hv : a.1.2.2 = (x.1.2.2 : OnePoint _) := (congrArg (fun p => p.1.2.2) hx).symm
        have hf : x.1.2.1 = a.1.2.1 := congrArg (fun p : Source ι q => p.1.2.1) hx
        have ht : intervalChart x.1.1 = t := congrArg (fun p : Source ι q => p.1.1) hx
        have hp : (F.point a).1.2.2 = (pushVector F.coord x.1.2.2 : OnePoint _) :=
          (congrArg (OnePoint.map (pushVector F.coord)) hv).trans rfl
        let y : Chart κ q := ⟨(x.1.1, Frame.complete F.coord a.1.2.1, pushVector F.coord x.1.2.2),
          (F.point a).2 _ hp⟩
        have hy : chart y = source (F.point a, t) :=
          Subtype.ext (Prod.ext ht (Prod.ext rfl hp.symm))
        rw [← hy, B.loopVector_chart, OnePoint.coe_eq_coe]
        funext k
        simp only [combine, y, Frame.complete, ← hs, F.coord.injective.extend_apply, hvec]
        rcases k with i | j
        · by_cases hi : ∃ l, G.coord l = i
          · obtain ⟨l, rfl⟩ := hi
            simp [pushVector, G.coord.injective.extend_apply, combine, hf]
          · simp [pushVector, Function.extend_apply' _ _ _ hi]
        · simp [pushVector, combine, hf]
      by_cases h : source (a, t) ∈ Set.range (chart : Chart ι q → Source ι q)
      · obtain ⟨x, hx⟩ := h
        rw [hgraph x hx, ← hx, C.loopVector_chart]
        rfl
      · rw [C.loopVector_of_notMem h, B.loopVector_of_notMem]
        · rfl
        rintro ⟨y, hy⟩
        have ht : intervalChart y.1.1 = t := congrArg (fun p : Source κ q => p.1.1) hy
        have hyv : (y.1.2.2 : OnePoint (Ambient κ q)) =
            OnePoint.map (pushVector F.coord) a.1.2.2 := congrArg (fun p => p.1.2.2) hy
        cases hv : a.1.2.2 using OnePoint.rec with
        | infty => rw [hv] at hyv; exact coe_ne_infty _ hyv
        | coe v => exact h ⟨⟨(y.1.1, a.1.2.1, v), a.2 v hv⟩,
            Subtype.ext (Prod.ext ht (Prod.ext rfl hv.symm))⟩

theorem smulHom_comp_spectrumMap [D.N.Normal] {g : D.K} {ε : ℤˣ} (h : C.Scales g ε)
    (hg : C.hom g ∈ D'.N) :
    D.smulHom g ≫ C.spectrumMap =
      C.spectrumMap ≫ if ε = 1 then 𝟙 _ else (D'.madsenTillmann.shift 1).reverse := by
  refine Spectrum.Hom.ext (funext fun q => ContinuousMap.ext fun x => ?_)
  induction x using Quotient.inductionOn with
  | _ a =>
    rcases Int.units_eq_one_or ε with rfl | rfl
    · refine Path.ext (funext fun t => ?_)
      refine (Quotient.sound (Or.inr ⟨C.hom g, hg, ?_⟩)).symm
      exact ((C.point_smul h a t).trans (by simp [turn])).symm
    · rw [if_neg (by decide)]
      refine Path.ext (funext fun t => ?_)
      refine (Quotient.sound (Or.inr ⟨C.hom g, hg, ?_⟩)).symm
      exact ((C.point_smul h a t).trans
        (by simp [turn, show (-1 : ℤˣ) ≠ 1 by decide])).symm

end ThomDatum.Contraction

end StableHomotopy

end Canon

end
