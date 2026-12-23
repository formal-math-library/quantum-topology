import Canon.Other.Proofs.StableHomotopy.BorelSpectrum
import Canon.Other.Proofs.StableHomotopy.MilnorConstruction
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Topology.Compactification.OnePoint.Basic
import Mathlib.Topology.Algebra.Order.Group
import Mathlib.Topology.Order.MonotoneContinuity
import Mathlib.Order.Interval.Set.IsoIoo
import Mathlib.Data.Fintype.Sum
import Mathlib.Topology.Instances.Matrix

/-!
# Madsen–Tillmann spectra

For a compact group `K` over `O(ι)` and a subgroup `N`, the `q`th space is the Thom space of the
orthogonal complement of the frame, over the space `(EK × frames in ℝ^ι ⊕ ℝ^q)/N`. For `N` normal
the group `K` acts, through `K/N`; this is the reflection action of a Madsen–Tillmann spectrum.
-/

noncomputable section

namespace Canon

namespace StableHomotopy

open CategoryTheory OnePoint Topology
open scoped unitInterval

/-- An open embedding read backwards into the one-point compactification of its domain. -/
def collapseMap {X Y : Type} (j : Y → X) : X → OnePoint Y :=
  Function.extend j (↑) fun _ => ∞

theorem continuous_collapseMap {X Y : Type} [TopologicalSpace X] [T2Space X] [TopologicalSpace Y]
    {j : Y → X} (hj : IsOpenEmbedding j) : Continuous (collapseMap j) := by
  refine continuous_def.2 fun s hs => ?_
  have h : ∀ y, collapseMap j (j y) = y := fun y => hj.injective.extend_apply _ _ y
  have h' : ∀ x, (¬∃ y, j y = x) → collapseMap j x = ∞ := fun x hx =>
    Function.extend_apply' _ _ _ hx
  by_cases hinf : ∞ ∈ s
  · have e : collapseMap j ⁻¹' s = (j '' ((↑) ⁻¹' s : Set Y)ᶜ)ᶜ := by
      ext x
      by_cases hx : ∃ y, j y = x
      · obtain ⟨y, rfl⟩ := hx
        simp [h, hj.injective.eq_iff]
      · simp only [Set.mem_preimage, h' x hx, hinf, Set.mem_compl_iff, Set.mem_image, true_iff]
        exact fun ⟨y, _, hy⟩ => hx ⟨y, hy⟩
    rw [e, isOpen_compl_iff]
    exact (((isOpen_iff_of_mem' hinf).1 hs).1.image hj.continuous).isClosed
  · have e : collapseMap j ⁻¹' s = j '' ((↑) ⁻¹' s : Set Y) := by
      ext x
      by_cases hx : ∃ y, j y = x
      · obtain ⟨y, rfl⟩ := hx
        simp [h, hj.injective.eq_iff]
      · simp only [Set.mem_preimage, h' x hx, hinf, Set.mem_image, false_iff]
        exact fun ⟨y, _, hy⟩ => hx ⟨y, hy⟩
    rw [e]
    exact hj.isOpenMap _ (hs.preimage continuous_coe)

/-- The increasing parametrisation of the open unit interval by the real line, odd about `1/2`. -/
def intervalChart (x : ℝ) : I :=
  ⟨((orderIsoIooNegOneOne ℝ x : ℝ) + 1) / 2,
    by linarith [(orderIsoIooNegOneOne ℝ x).2.1], by linarith [(orderIsoIooNegOneOne ℝ x).2.2]⟩

theorem isOpenEmbedding_intervalChart : IsOpenEmbedding intervalChart := by
  have h : IsOpenEmbedding (fun x : ℝ => ((orderIsoIooNegOneOne ℝ x : ℝ) + 1) / 2) := by
    have h₁ : IsOpenEmbedding (fun x : ℝ => (x + 1) / 2) :=
      ((Homeomorph.addRight (1 : ℝ)).trans
        (Homeomorph.mulRight₀ (2⁻¹ : ℝ) (by norm_num))).isOpenEmbedding
    exact h₁.comp (isOpen_Ioo.isOpenEmbedding_subtypeVal.comp
      (orderIsoIooNegOneOne ℝ).toHomeomorph.isOpenEmbedding)
  have hc : Continuous intervalChart := h.continuous.subtype_mk _
  refine ⟨IsEmbedding.of_comp hc continuous_subtype_val h.isEmbedding, ?_⟩
  have e : Set.range intervalChart = Subtype.val ⁻¹'
      Set.range (fun x : ℝ => ((orderIsoIooNegOneOne ℝ x : ℝ) + 1) / 2) := by
    ext t
    simp [intervalChart, Subtype.ext_iff]
  rw [e]
  exact h.isOpen_range.preimage continuous_subtype_val

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The coordinates `ℝ^ι ⊕ ℝ^q`. -/
abbrev Ambient (ι : Type) (q : ℕ) := ι ⊕ Fin q → ℝ

/-- A tuple of vectors that is orthonormal for the standard inner product. -/
def IsOrthonormalFrame {ι : Type} [Fintype ι] [DecidableEq ι] {q : ℕ} (f : ι → Ambient ι q) :
    Prop :=
  ∀ i j, ∑ k, f i k * f j k = if i = j then 1 else 0

/-- The orthonormal `ι`-frames in `ℝ^ι ⊕ ℝ^q`. -/
abbrev Frame (ι : Type) [Fintype ι] [DecidableEq ι] (q : ℕ) :=
  {f : ι → Ambient ι q // IsOrthonormalFrame f}

namespace Frame

theorem sum_mul {q : ℕ} (f : Frame ι q) (i j : ι) :
    ∑ k, f.1 i k * f.1 j k = if i = j then 1 else 0 := f.2 i j

variable {q : ℕ}

/-- The standard frame of `ℝ^ι`. -/
def standard (ι : Type) [Fintype ι] [DecidableEq ι] (q : ℕ) : Frame ι q :=
  ⟨fun i => Sum.elim (fun j => if i = j then 1 else 0) 0, fun i j => by
    simp [Fintype.sum_sum_type]⟩

instance : MulAction (Matrix.orthogonalGroup ι ℝ) (Frame ι q) where
  smul A f := ⟨fun j => ∑ i, (A : Matrix ι ι ℝ) j i • f.1 i, fun a b => by
    have h := congrFun (congrFun ((Matrix.mem_orthogonalGroup_iff ι ℝ).1 A.2) a) b
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] at h
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm, ← h]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    calc ∑ j, ∑ k, (A : Matrix ι ι ℝ) a j * f.1 j k * ((A : Matrix ι ι ℝ) b i * f.1 i k)
        = ∑ j, (A : Matrix ι ι ℝ) a j * (A : Matrix ι ι ℝ) b i * ∑ k, f.1 j k * f.1 i k :=
          Finset.sum_congr rfl fun j _ => by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring
      _ = _ := by simp [f.sum_mul, -Fintype.sum_sum_type]⟩
  one_smul f := Subtype.ext <| funext fun j => by
    change ∑ i, ((1 : Matrix.orthogonalGroup ι ℝ) : Matrix ι ι ℝ) j i • f.1 i = f.1 j
    simp [Matrix.one_apply]
  mul_smul A B f := Subtype.ext <| funext fun j => by
    change ∑ i, (A * B : Matrix.orthogonalGroup ι ℝ).1 j i • f.1 i =
      ∑ k, (A : Matrix ι ι ℝ) j k • ∑ i, (B : Matrix ι ι ℝ) k i • f.1 i
    simp only [Submonoid.coe_mul, Matrix.mul_apply, Finset.sum_smul, Finset.smul_sum, smul_smul]
    exact Finset.sum_comm

theorem smul_coe (A : Matrix.orthogonalGroup ι ℝ) (f : Frame ι q) (j : ι) :
    (A • f).1 j = ∑ i, (A : Matrix ι ι ℝ) j i • f.1 i := rfl

/-- The frame viewed in one more auxiliary coordinate, the new one first. -/
def raise (f : Frame ι q) : Frame ι (q + 1) :=
  ⟨fun i => Sum.elim (f.1 i ∘ Sum.inl) (Fin.cons 0 (f.1 i ∘ Sum.inr)), fun i j => by
    rw [← f.2 i j, Fintype.sum_sum_type, Fintype.sum_sum_type, Fin.sum_univ_succ]
    simp⟩

theorem continuous_coord (i : ι) (k : ι ⊕ Fin q) : Continuous fun f : Frame ι q => f.1 i k :=
  (continuous_apply_apply i k).comp continuous_subtype_val

theorem continuous_smul_const (A : Matrix.orthogonalGroup ι ℝ) :
    Continuous fun f : Frame ι q => A • f := by
  refine Continuous.subtype_mk (continuous_pi fun j => continuous_pi fun k => ?_) _
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  exact continuous_finsetSum _ fun i _ => continuous_const.mul (continuous_coord i k)

theorem continuous_raise : Continuous (raise : Frame ι q → Frame ι (q + 1)) := by
  refine Continuous.subtype_mk (continuous_pi fun i => continuous_pi fun k => ?_) _
  rcases k with a | a
  · simpa using continuous_coord i (Sum.inl a)
  · induction a using Fin.cases with
    | zero => simpa using continuous_const
    | succ a =>
      simpa using continuous_coord i (Sum.inr a)

end Frame

/-- The splitting off of the first auxiliary coordinate. -/
def splitFirst (q : ℕ) : Ambient ι (q + 1) ≃ₜ ℝ × Ambient ι q where
  toFun w := (w (Sum.inr 0), fun k => w (k.map id Fin.succ))
  invFun p := Sum.elim (p.2 ∘ Sum.inl) (Fin.cons p.1 (p.2 ∘ Sum.inr))
  left_inv w := by
    ext (k | k)
    · rfl
    · induction k using Fin.cases <;> simp
  right_inv p := by
    refine Prod.ext (by simp) (funext fun k => ?_)
    rcases k with k | k <;> simp
  continuous_toFun := (continuous_apply _).prodMk (continuous_pi fun _ => continuous_apply _)
  continuous_invFun := by
    refine continuous_pi fun k => ?_
    rcases k with a | a
    · simp only [Sum.elim_inl, Function.comp_apply]
      fun_prop
    · induction a using Fin.cases with
      | zero => simpa using continuous_fst
      | succ a =>
        simpa [Function.comp_def] using
          (continuous_apply (Sum.inr a)).comp (continuous_snd (X := ℝ) (Y := Ambient ι q))

/-- A vector and the suspension coordinate, as a point of `I × OnePoint (ℝ^ι ⊕ ℝ^q)`. -/
def suspensionChart (q : ℕ) (w : Ambient ι (q + 1)) : I × OnePoint (Ambient ι q) :=
  (intervalChart (splitFirst q w).1, ((splitFirst q w).2 : OnePoint (Ambient ι q)))

omit [Fintype ι] [DecidableEq ι] in
theorem isOpenEmbedding_suspensionChart (q : ℕ) :
    IsOpenEmbedding (suspensionChart q : Ambient ι (q + 1) → _) :=
  (isOpenEmbedding_intervalChart.prodMap OnePoint.isOpenEmbedding_coe).comp
    (splitFirst q).isOpenEmbedding

/-- The suspension of the one-point compactification. -/
def suspendVector (q : ℕ) : I × OnePoint (Ambient ι q) → OnePoint (Ambient ι (q + 1)) :=
  collapseMap (suspensionChart q)

omit [Fintype ι] [DecidableEq ι] in
theorem suspendVector_collapse (q : ℕ) (t : I) (v : OnePoint (Ambient ι q))
    (h : t = 0 ∨ t = 1 ∨ v = ∞) : suspendVector q (t, v) = ∞ := by
  unfold suspendVector collapseMap
  refine (Function.extend_apply' _ _ _ ?_).trans rfl
  rintro ⟨w, hw⟩
  simp only [suspensionChart, Prod.mk.injEq] at hw
  obtain ⟨rfl, rfl⟩ := hw
  rcases h with h | h | h
  · have h' := congrArg Subtype.val h
    simp only [intervalChart, Set.Icc.coe_zero] at h'
    linarith [(orderIsoIooNegOneOne ℝ (splitFirst q w).1).2.1]
  · have h' := congrArg Subtype.val h
    simp only [intervalChart, Set.Icc.coe_one] at h'
    linarith [(orderIsoIooNegOneOne ℝ (splitFirst q w).1).2.2]
  · exact coe_ne_infty _ h

/-- A compact group `K` over `O(ι)` and a closed subgroup `N`, the datum of a Madsen–Tillmann
spectrum: the restriction of `ρ` to `N` gives the bundle `V → BN`, of rank the number of
coordinates, of which the Thom spectrum is formed. When `N` is normal the group `K / N` acts on that
bundle.


-/
structure ThomDatum (ι : Type) [Fintype ι] [DecidableEq ι] where
  /-- The group. -/
  K : Type
  [group : Group K]
  [topologicalSpace : TopologicalSpace K]
  [isTopologicalGroup : IsTopologicalGroup K]
  [compactSpace : CompactSpace K]
  [t2Space : T2Space K]
  /-- The homomorphism to the orthogonal group. -/
  ρ : K →* Matrix.orthogonalGroup ι ℝ
  continuous_ρ : Continuous ρ
  /-- The subgroup whose classifying space carries the spectrum. -/
  N : Subgroup K
  /-- The subgroup is closed, so that it is compact and `EK` is a universal space for it. -/
  isClosed_N : IsClosed (N : Set K)

instance (D : ThomDatum ι) : Group D.K := D.group
instance (D : ThomDatum ι) : TopologicalSpace D.K := D.topologicalSpace
instance (D : ThomDatum ι) : IsTopologicalGroup D.K := D.isTopologicalGroup
instance (D : ThomDatum ι) : CompactSpace D.K := D.compactSpace
instance (D : ThomDatum ι) : T2Space D.K := D.t2Space

namespace ThomDatum

variable (D : ThomDatum ι) {q : ℕ}

/-- A point of `EK`, a frame, and a vector orthogonal to the frame or the point at infinity. -/
abbrev Point (q : ℕ) :=
  {p : UniversalSpace D.K × Frame ι q × OnePoint (Ambient ι q) //
    ∀ w : Ambient ι q, p.2.2 = (w : OnePoint (Ambient ι q)) → ∀ i, ∑ k, p.2.1.1 i k * w k = 0}

theorem orthogonal_smul (g : D.K) (p : D.Point q) (w : Ambient ι q)
    (hw : p.1.2.2 = (w : OnePoint (Ambient ι q))) (i : ι) :
    ∑ k, (D.ρ g • p.1.2.1).1 i k * w k = 0 := by
  simp only [Frame.smul_coe, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp [mul_assoc, ← Finset.mul_sum, p.2 w hw]

instance mulActionPoint : MulAction D.K (D.Point q) where
  smul g p := ⟨(g • p.1.1, D.ρ g • p.1.2.1, p.1.2.2), D.orthogonal_smul g p⟩
  one_smul p := Subtype.ext <| by
    change ((1 : D.K) • p.1.1, D.ρ 1 • p.1.2.1, p.1.2.2) = p.1
    simp
  mul_smul g h p := Subtype.ext <| by
    change ((g * h) • p.1.1, D.ρ (g * h) • p.1.2.1, p.1.2.2) =
      (g • h • p.1.1, D.ρ g • D.ρ h • p.1.2.1, p.1.2.2)
    simp [mul_smul]

/-- Points with infinite vector are identified, as are points in one orbit of `N`. -/
def thomSetoid (q : ℕ) : Setoid (D.Point q) where
  r a b := a.1.2.2 = ∞ ∧ b.1.2.2 = ∞ ∨ ∃ g ∈ D.N, g • a = b
  iseqv :=
    { refl := fun a => Or.inr ⟨1, one_mem _, one_smul _ _⟩
      symm := by
        rintro a b (h | ⟨g, hg, rfl⟩)
        · exact Or.inl h.symm
        · exact Or.inr ⟨g⁻¹, inv_mem hg, inv_smul_smul g a⟩
      trans := by
        rintro a b c (⟨ha, hb⟩ | ⟨g, hg, rfl⟩) (⟨hb', hc⟩ | ⟨h, hh, rfl⟩)
        · exact Or.inl ⟨ha, hc⟩
        · exact Or.inl ⟨ha, hb⟩
        · exact Or.inl ⟨hb', hc⟩
        · exact Or.inr ⟨h * g, mul_mem hh hg, mul_smul h g a⟩ }

/-- The Thom space of the complement of the tautological frame over the `N`-orbits. -/
abbrev ThomSpace (q : ℕ) := Quotient (D.thomSetoid q)

/-- The base point. -/
def basePoint (q : ℕ) : D.ThomSpace q :=
  Quotient.mk _ ⟨(UniversalSpace.point, Frame.standard ι q, ∞), fun w hw => absurd hw.symm
    (coe_ne_infty w)⟩

theorem orthogonal_suspend (p : I × D.Point q) (w : Ambient ι (q + 1))
    (hw : suspendVector q (p.1, p.2.1.2.2) = (w : OnePoint (Ambient ι (q + 1)))) (i : ι) :
    ∑ k, p.2.1.2.1.raise.1 i k * w k = 0 := by
  by_cases h : ∃ y, suspensionChart q y = (p.1, p.2.1.2.2)
  · obtain ⟨y, hy⟩ := h
    simp only [suspendVector] at hw
    rw [collapseMap, ← hy, (isOpenEmbedding_suspensionChart q).injective.extend_apply] at hw
    obtain rfl := OnePoint.coe_injective hw
    have hz : (fun k => y (k.map id Fin.succ) : Ambient ι q) = (splitFirst q y).2 := rfl
    have h0 := p.2.2 _ (congrArg Prod.snd hy).symm i
    simp only [splitFirst, Homeomorph.homeomorph_mk_coe, Equiv.coe_fn_mk,
      Fintype.sum_sum_type] at h0
    simpa [Frame.raise, Fintype.sum_sum_type, Fin.sum_univ_succ] using h0
  · simp only [suspendVector] at hw
    rw [collapseMap, Function.extend_apply' _ _ _ h] at hw
    exact absurd hw.symm (coe_ne_infty w)

/-- A point suspended once. -/
def suspendPoint (p : I × D.Point q) : D.Point (q + 1) :=
  ⟨(p.2.1.1, p.2.1.2.1.raise, suspendVector q (p.1, p.2.1.2.2)), D.orthogonal_suspend p⟩

theorem continuous_suspendPoint : Continuous (D.suspendPoint (q := q)) :=
  Continuous.subtype_mk
    (((continuous_fst.comp continuous_subtype_val).comp continuous_snd).prodMk
      ((Frame.continuous_raise.comp
          ((continuous_fst.comp (continuous_snd.comp continuous_subtype_val)).comp
            continuous_snd)).prodMk
        ((continuous_collapseMap (isOpenEmbedding_suspensionChart q)).comp
          (continuous_fst.prodMk ((continuous_snd.comp
            (continuous_snd.comp continuous_subtype_val)).comp continuous_snd))))) _

theorem suspendPoint_infty {t : I} {a : D.Point q} (h : t = 0 ∨ t = 1 ∨ a.1.2.2 = ∞) :
    (D.suspendPoint (t, a)).1.2.2 = ∞ := suspendVector_collapse q t _ h

theorem smul_suspendPoint (g : D.K) (t : I) (a : D.Point q) :
    D.suspendPoint (t, g • a) = g • D.suspendPoint (t, a) := by
  refine Subtype.ext (Prod.ext rfl (Prod.ext (Subtype.ext (funext fun j => ?_)) rfl))
  change ((D.ρ g • a.1.2.1).raise).1 j = (D.ρ g • a.1.2.1.raise).1 j
  ext (k | k)
  · simp [Frame.raise, Frame.smul_coe]
  · induction k using Fin.cases <;> simp [Frame.raise, Frame.smul_coe]

/-- The suspension of a point, as a class. -/
def suspendClass (p : I × D.ThomSpace q) : D.ThomSpace (q + 1) :=
  Quotient.lift (fun a => Quotient.mk _ (D.suspendPoint (p.1, a))) (fun a b h =>
    Quotient.sound (by
      rcases h with ⟨ha, hb⟩ | ⟨g, hg, rfl⟩
      · exact Or.inl ⟨D.suspendPoint_infty (Or.inr (Or.inr ha)),
          D.suspendPoint_infty (Or.inr (Or.inr hb))⟩
      · exact Or.inr ⟨g, hg, (D.smul_suspendPoint g p.1 a).symm⟩)) p.2

theorem continuous_suspendClass : Continuous (D.suspendClass (q := q)) :=
  isQuotientMap_quotient_mk'.continuous_lift_prod_right (g := D.suspendClass)
    (continuous_quotient_mk'.comp D.continuous_suspendPoint)

/-- The Madsen–Tillmann spectrum `Σᵏ MTN` of the subgroup `N`, with `k` the number of coordinates:
its `q`th space is the Thom space of the rank `q` complement over the approximation
`(EK × frames in ℝ^ι ⊕ ℝ^q) / N` to the classifying space of `N`.


-/
def madsenTillmann : Spectrum where
  space q := TopCat.of (D.ThomSpace q)
  base q := D.basePoint q
  structureMap q := ⟨D.suspendClass, D.continuous_suspendClass⟩
  structureMap_collapse q t x h := by
    induction x using Quotient.inductionOn with
    | _ a =>
      refine Quotient.sound (Or.inl ⟨D.suspendPoint_infty ?_, rfl⟩)
      rcases h with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · rcases Quotient.exact h with ⟨h', -⟩ | ⟨g, -, h'⟩
        · exact Or.inr (Or.inr h')
        · exact Or.inr (Or.inr (congrArg (fun b => b.1.2.2) h'))

theorem continuous_smul_point (g : D.K) : Continuous fun a : D.Point q => g • a := by
  refine Continuous.subtype_mk ?_ _
  exact ((continuous_const_smul g).comp (continuous_fst.comp continuous_subtype_val)).prodMk
    (((Frame.continuous_smul_const _).comp
      (continuous_fst.comp (continuous_snd.comp continuous_subtype_val))).prodMk
      (continuous_snd.comp (continuous_snd.comp continuous_subtype_val)))

variable [D.N.Normal]

/-- Translation of the classes by an element of the ambient group. -/
def smulClass (g : D.K) : D.ThomSpace q → D.ThomSpace q :=
  Quotient.map (g • ·) fun a b h => by
    rcases h with ⟨ha, hb⟩ | ⟨n, hn, rfl⟩
    · exact Or.inl ⟨ha, hb⟩
    · exact Or.inr ⟨g * n * g⁻¹, Subgroup.Normal.conj_mem ‹_› n hn g, by simp [mul_smul]⟩

/-- Translation by an element of the ambient group, as a map of spectra. -/
def smulHom (g : D.K) : D.madsenTillmann ⟶ D.madsenTillmann where
  app _ := ⟨D.smulClass g, (D.continuous_smul_point g).quotient_map' _⟩
  map_base _ := Quotient.sound (Or.inl ⟨rfl, rfl⟩)
  comm q t x := by
    induction x using Quotient.inductionOn with
    | _ a => exact congrArg (Quotient.mk _) (D.smul_suspendPoint g t a).symm

theorem smulHom_mul (g h : D.K) : D.smulHom (g * h) = D.smulHom h ≫ D.smulHom g := by
  refine Spectrum.Hom.ext (funext fun q => ContinuousMap.ext fun x => ?_)
  induction x using Quotient.inductionOn with
  | _ a => exact congrArg (Quotient.mk _) (mul_smul g h a)

theorem smulHom_of_mem {g : D.K} (hg : g ∈ D.N) : D.smulHom g = 𝟙 _ := by
  refine Spectrum.Hom.ext (funext fun q => ContinuousMap.ext fun x => ?_)
  induction x using Quotient.inductionOn with
  | _ a => exact (Quotient.sound (Or.inr ⟨g, hg, rfl⟩)).symm

theorem smulHom_congr {Q : Type} [Group Q] {χ : D.K →* Q} (hN : χ.ker = D.N) {g h : D.K}
    (e : χ g = χ h) : D.smulHom g = D.smulHom h := by
  have hm : h⁻¹ * g ∈ D.N := by rw [← hN, MonoidHom.mem_ker]; simp [e]
  rw [← mul_inv_cancel_left h g, D.smulHom_mul, D.smulHom_of_mem hm, Category.id_comp]

/-- The action of a quotient `Q` of the ambient group by `N` on the Madsen–Tillmann spectrum;
for the extended symmetry group and the sign it is the involution `β`.

-/
def betaSpectrum {Q : Type} [Group Q] [Finite Q] (χ : D.K →* Q) (hχ : Function.Surjective χ)
    (hN : χ.ker = D.N) : BorelSpectrum Q where
  V := D.madsenTillmann
  ρ :=
    have key : ∀ {g h : D.K}, χ g = χ h → D.smulHom g = D.smulHom h := D.smulHom_congr hN
    { toFun := fun x => D.smulHom (Function.surjInv hχ x)
      map_one' := by
        have h1 : D.smulHom 1 = 𝟙 _ := D.smulHom_of_mem (one_mem _)
        rw [key (h := 1) (by simp [Function.surjInv_eq hχ]), h1]
        rfl
      map_mul' := fun x y => by
        rw [End.mul_def, ← D.smulHom_mul]
        exact key (by simp [Function.surjInv_eq hχ]) }

end ThomDatum

end StableHomotopy

end Canon

end
