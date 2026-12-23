import Canon.Other.Proofs.Lemmas.Skein.BoxAlgebra.RowValue
import Canon.Other.Proofs.Lemmas.Skein.Encircling.ColourStack
import Canon.Other.Proofs.Lemmas.Skein.Finiteness.BandReduction.Expansion
import Canon.Other.Proofs.Lemmas.Skein.Finiteness.ClosureTest.SlideOff
import Mathlib.Algebra.Polynomial.AlgebraMap

/-!
# A coloured loop round a flat row

One loop round a flat row acts on the value of the row as an element of the Temperley-Lieb algebra
that depends only on the positions of the strands, with the eigenvalue of the loop as the
coefficient of the identity; a polynomial threaded along a loop acts as the polynomial of this
element.

## Main results

* `Canon.Skein.BoxAlgebra.exists_loopElement`
* `Canon.Skein.BoxAlgebra.exists_loopThreading`
-/

noncomputable section

open Set Function Bundle
open scoped Manifold ContDiff

namespace Canon

namespace PlanarMatching

/-- A stack through fewer points is not the identity matching. -/
theorem comp_ne_id_of_lt {n m : ℕ} (D₁ : PlanarMatching n m) (D₂ : PlanarMatching m n)
    (h : m < n) : D₁.comp D₂ ≠ PlanarMatching.id n := by
  intro hid
  obtain ⟨i, i', hi⟩ : ∃ i i', D₁.partner (Sum.inl i) = Sum.inl i' := by
    by_contra hno
    simp only [not_exists] at hno
    have hr : ∀ i, ∃ j, D₁.partner (Sum.inl i) = Sum.inr j := fun i =>
      match hp : D₁.partner (Sum.inl i) with
      | Sum.inl i' => absurd hp (hno i i')
      | Sum.inr j => ⟨j, rfl⟩
    choose f hf using hr
    refine h.not_ge ?_
    simpa using Fintype.card_le_of_injective f fun a b e => Sum.inl_injective
      (D₁.partner_involutive.injective ((hf a).trans ((congrArg Sum.inr e).trans (hf b).symm)))
  have hr := stackSetoid_rel_lower D₁ D₂ (Sum.inl i)
  rw [hi] at hr
  have hne : i ≠ i' := fun e => D₁.partner_ne (Sum.inl i) (hi.trans (congrArg Sum.inl e.symm))
  have := (stackPartner_eq_iff D₁ D₂ (x := Sum.inl i) (y := Sum.inl i')).2
    ⟨by simpa using Ne.symm hne, hr⟩
  rw [show stackPartner D₁ D₂ = (D₁.comp D₂).partner from rfl, hid] at this
  simp at this

end PlanarMatching

namespace Skein.Encircling

open LineKink (Space framed)

/-- The radial circle at a level is the meridian there. -/
lemma radialMeridian_eq_meridianAt (τ : ℝ) : radialMeridian τ = meridianAt τ := by
  refine congrArg range (funext fun t => Prod.ext ?_ ?_) <;> ext i <;> fin_cases i <;>
    simp [circlePt, polarPt]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {φ : Space → M} {C : Set (TangentBundle I M)}
  {Q : Set (Space × Space)} {L X : FramedLink I M}

/-- Framed points added outside the box join the rest and those added inside join what is held. -/
lemma HoldsInBox.add (h : HoldsInBox φ C Q L) {D : Set (TangentBundle I M)}
    {P : Set (Space × Space)} (hD : Disjoint (TotalSpace.proj '' D) (φ '' modelBox))
    (hP : ∀ q ∈ P, q.1 ∈ modelBox) (e : X.support = L.support ∪ D ∪ framed I φ '' P) :
    HoldsInBox φ (C ∪ D) (Q ∪ P) X := by
  refine ⟨?_, ?_⟩
  · rw [image_union]
    exact disjoint_union_left.2 ⟨h.1, hD⟩
  · rw [e, h.2, inBox_union, show inBox P = P from sep_eq_self_iff_mem_true.2 hP, image_union]
    ac_rfl

/-- A link that holds a looped row is a link of the row and the loops. -/
lemma HoldsInBox.support_loopedRow {n : ℕ} {x : Fin n → ℝ} {T : Finset ℝ}
    (hT : ∀ τ ∈ T, |τ| < 1) (hX : HoldsInBox φ C (loopedRow x T) X)
    (h : HoldsInBox φ C (planarLift (rowLines x)) L) :
    X.support = L.support ∪ framed I φ '' ⋃ τ ∈ T, meridianAt τ := by
  rw [hX.2, h.2, loopedRow_eq, inBox_union,
    show inBox (⋃ τ ∈ T, meridianAt τ) = ⋃ τ ∈ T, meridianAt τ from
      sep_eq_self_iff_mem_true.2 fun q hq => by
        obtain ⟨τ, hτ, hq⟩ := mem_iUnion₂.1 hq
        exact mem_modelBox_of_mem_meridianAt (hT τ hτ) hq,
    image_union, union_assoc]

variable [FiniteDimensional ℝ E] [T2Space M] {o : ManifoldOrientation I M} {R : Type*}
  [CommRing R] (A : Rˣ)

/-- **Loops reframed.** Beside straight strands there are loops framed along the axis and radial
loops at any levels of the box, of one class. -/
theorem HoldsInBox.exists_loops (hφ : IsPositiveEmbedding o φ) {n : ℕ} {x : Fin n → ℝ}
    (hx : ∀ i, |x i| < 3 / 4) (h : HoldsInBox φ C (planarLift (rowLines x)) L) {T : Finset ℝ}
    (hT : ∀ τ ∈ T, |τ| < 1) :
    ∃ La Lr, HoldsInBox φ C (planarLift (rowLines x) ∪ ⋃ τ ∈ T, axisMeridian τ) La ∧
      HoldsInBox φ C (loopedRow x T) Lr ∧
      SkeinModule.mk o R A La = SkeinModule.mk o R A Lr := by
  set Q₀ := planarLift (rowLines x)
  suffices key : ∀ S : Finset ℝ, ∀ T' : Finset ℝ, (∀ τ ∈ S, |τ| < 1) → Disjoint S T' →
      ∀ K, HoldsInBox φ C (Q₀ ∪ ⋃ τ ∈ T', meridianAt τ) K →
      ∃ La Lr, HoldsInBox φ C ((Q₀ ∪ ⋃ τ ∈ T', meridianAt τ) ∪ ⋃ τ ∈ S, axisMeridian τ) La ∧
        HoldsInBox φ C (Q₀ ∪ ⋃ τ ∈ S ∪ T', meridianAt τ) Lr ∧
        SkeinModule.mk o R A La = SkeinModule.mk o R A Lr by
    obtain ⟨La, Lr, ha, hr, e⟩ := key T ∅ hT (Finset.disjoint_empty_right T) L (by simpa using h)
    refine ⟨La, Lr, by simpa using ha, ?_, e⟩
    rw [loopedRow_eq]
    simpa using hr
  intro S
  induction S using Finset.induction_on with
  | empty => exact fun T' _ _ K hK => ⟨K, K, by simpa using hK, by simpa using hK, rfl⟩
  | insert τ S hτS ih =>
    intro T' hS hdis K hK
    have hτ := hS τ (Finset.mem_insert_self τ S)
    have hS' : ∀ σ ∈ S, |σ| < 1 := fun σ hσ => hS σ (Finset.mem_insert_of_mem hσ)
    obtain ⟨hτT, hdis'⟩ := Finset.disjoint_insert_left.1 hdis
    have hlines : ∀ t, graphPt (polarPt (3 / 4) t) τ ∉ Prod.fst '' Q₀ := by
      rintro t ⟨q, hq, e⟩
      obtain ⟨⟨i, hi⟩, h2, -⟩ := hq
      rw [e] at hi h2
      replace hi : 3 / 4 * Real.cos t = x i := hi
      replace h2 : -(3 / 4 * Real.sin t) = 0 := h2
      have := abs_lt.1 (hx i)
      rcases Real.sin_eq_zero_iff_cos_eq.1 (by linarith : Real.sin t = 0) with hc | hc <;>
        rw [hc] at hi <;> linarith [this.1, this.2]
    have hloops : ∀ t, ∀ T'' : Finset ℝ, τ ∉ T'' →
        graphPt (polarPt (3 / 4) t) τ ∉ Prod.fst '' ⋃ σ ∈ T'', meridianAt σ := by
      rintro t T'' hn ⟨q, hq, e⟩
      obtain ⟨σ, hσ, hq⟩ := mem_iUnion₂.1 hq
      have h1 : q.1 1 = σ := (axisRadiusSq_of_mem_meridianAt hq).2.1
      rw [e] at h1
      exact hn ((show τ = σ from h1) ▸ hσ)
    have hφi := fun p => (hφ.bijective_mfderiv p).injective
    obtain ⟨-, Kr, -, hKr, -⟩ := exists_hoop hφ.2.1 hφ.1.injective hφi hK hτ fun t => by
      rw [image_union]
      exact fun hm => hm.elim (hlines t) (hloops t T' hτT)
    obtain ⟨L₁, Lr, h₁, hr, e₁⟩ := ih (insert τ T') hS'
      (Finset.disjoint_insert_right.2 ⟨hτS, hdis'⟩) Kr (hKr.congr (congrArg inBox (by
        rw [radialMeridian_eq_meridianAt, Finset.set_biUnion_insert]; ac_rfl)))
    obtain ⟨L₂, -, h₂, -, -⟩ := ih T' hS' hdis' K hK
    obtain ⟨La, L₃, ha, h₃, hiso⟩ := exists_hoop hφ.2.1 hφ.1.injective hφi h₂ hτ fun t => by
      rw [image_union, image_union]
      rintro ((hm | hm) | ⟨q, hq, e⟩)
      · exact hlines t hm
      · exact hloops t T' hτT hm
      · obtain ⟨σ, hσ, s, rfl⟩ := mem_iUnion₂.1 hq
        exact hτS ((show σ = τ from congrArg (fun p : Space => p 1) e) ▸ hσ)
    refine ⟨La, Lr, ha.congr (congrArg inBox ?_), hr.congr (congrArg inBox ?_), ?_⟩
    · rw [Finset.set_biUnion_insert]
      ac_rfl
    · rw [Finset.union_insert, Finset.insert_union]
    · rw [SkeinModule.mk_eq_mk_of_isIsotopic hiso, ← e₁,
        SkeinModule.mk_eq_mk_of_isIsotopic (h₃.isIsotopic h₁ (congrArg inBox ?_))]
      rw [radialMeridian_eq_meridianAt, Finset.set_biUnion_insert]
      ac_rfl

variable (o)

/-- **One loop round a row.** Round strands near the middle of the box one loop is its
eigenvalue times the row plus flat tangles in the place of the row whose matchings turn back. -/
theorem exists_loop_expansion {n : ℕ} (x : Fin n → ℝ) (hx : StrictMono x)
    (hxs : ∀ i, |x i| < 1 / 16) :
    ∃ (ι : Type) (_ : Fintype ι) (coef : ι → R) (T : ι → Set (ℝ × ℝ))
      (D : ι → PlanarMatching n n) (c : ι → ℕ),
      (∀ i, IsPlanarTangle x x (-1) 1 (T i) (D i) (c i) ∧ (∀ z ∈ T i, |z.1| < 1) ∧
        D i ≠ PlanarMatching.id n) ∧
      ∀ φ : Space → M, IsPositiveEmbedding o φ → ∀ (C : Set (TangentBundle I M))
        (L L₀ : FramedLink I M),
        HoldsInBox φ C (loopedRow x {0}) L → HoldsInBox φ C (loopedRow x ∅) L₀ →
        ∃ L' : ι → FramedLink I M, (∀ i, HoldsInBox φ C (planarLift (T i)) (L' i)) ∧
          SkeinModule.mk o R A L - loopEigen A n • SkeinModule.mk o R A L₀ =
            ∑ i, coef i • SkeinModule.mk o R A (L' i) := by
  match n, x, hx, hxs with
  | 0, x, _, _ =>
    refine ⟨Fin 0, inferInstance, Fin.elim0, Fin.elim0, Fin.elim0, Fin.elim0, fun i => i.elim0,
      fun φ hφ C L L₀ h h₀ => ⟨Fin.elim0, fun i => i.elim0, ?_⟩⟩
    rw [loopedRow_eq, Finset.set_biUnion_singleton] at h
    rw [h.mk_eq_smul_of_meridianAt hφ (h₀.congr (by simp [loopedRow_eq])) one_pos (by norm_num)
      fun q hq => hq.1.elim fun i _ => i.elim0, Finset.univ_eq_empty, Finset.sum_empty,
      sub_eq_zero]
    congr 1
    simp [loopEigen]
    ring
  | 1, x, _, hxs =>
    refine ⟨Fin 0, inferInstance, Fin.elim0, Fin.elim0, Fin.elim0, Fin.elim0, fun i => i.elim0,
      fun φ hφ C L L₀ h h₀ => ⟨Fin.elim0, fun i => i.elim0, ?_⟩⟩
    rw [oneStrandValue x (hxs 0) φ hφ C L L₀ h h₀, sub_self, Finset.univ_eq_empty,
      Finset.sum_empty]
  | k + 2, x, hx, hxs =>
    obtain ⟨ι, hι, coef, N, hN⟩ := exists_expands (o := o) (A := A) x hx hxs
    refine ⟨ι, hι, coef, fun i => (N i).lower ∪ (N i).straight ∪ (N i).upper,
      fun i => (N i).lowerMatching.comp (N i).upperMatching,
      fun i => (N i).lowerCircles + (N i).upperCircles +
        PlanarMatching.loopCount (N i).lowerMatching (N i).upperMatching,
      fun i => ⟨?_, ?_, PlanarMatching.comp_ne_id_of_lt _ _ (by omega)⟩, hN⟩
    · obtain ⟨h₀, h₁⟩ := abs_le.1 (le_refl |(N i).level|)
      have hw := (N i).width_pos
      have hl := (N i).abs_level_lt
      have hy := (N i).middle_strictMono.injective
      have hall := ((N i).isPlanarTangle_lower.stack (by linarith) (by linarith) hy
        (BoxAlgebra.isPlanarTangle_segments hy
          (show (N i).level - (N i).width < (N i).level + (N i).width by linarith))).stack
            (by linarith) (by linarith) hy (N i).isPlanarTangle_upper
      rw [PlanarMatching.comp_id, PlanarMatching.loopCount_id_right, add_zero, add_zero] at hall
      convert hall using 1
      ext z
      simp only [mem_union, NarrowTangle.straight, BoxAlgebra.mem_segments, mem_ofPred_eq,
        mem_Icc, abs_le]
      constructor <;> rintro ((hz | ⟨⟨ha, hb⟩, hz⟩) | hz) <;>
        first
        | exact .inl (.inl hz)
        | exact .inr hz
        | exact .inl (.inr ⟨⟨by linarith, by linarith⟩, hz⟩)
    · rintro z ((hz | ⟨-, l, hz⟩) | hz)
      · linarith [(N i).abs_fst_le z (.inl hz)]
      · rw [hz]
        linarith [(N i).abs_middle_lt l]
      · linarith [(N i).abs_fst_le z (.inr hz)]

end Skein.Encircling

namespace Skein.BoxAlgebra

open LineKink (Space framed)
open Encircling CategoryTheory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H' M] [IsManifold J ∞ M]
  {o : ManifoldOrientation J M} {p : M → F} {W W' : FibreWindow I o p}

omit [FiniteDimensional ℝ E] [IsManifold I ∞ F] [T2Space M] in
/-- A window that changes the levels has the meridians of the first at the changed levels. -/
lemma IsSubWindow.image_framed_meridianAt {f : ℝ → ℝ} (hW : IsSubWindow W W' (Prod.map id f))
    (hf : ContDiff ℝ ∞ f) (s : ℝ) :
    framed J W'.space '' meridianAt s = framed J W.space '' meridianAt (f s) := by
  rw [meridianAt, meridianAt, ← range_comp, ← range_comp]
  refine congrArg range (funext fun t => ?_)
  set ψ := verticalShear (Prod.map (id : ℝ → ℝ) f) (fun _ => 0) 1
  have hsm : ContDiff ℝ ∞ ψ := contDiff_verticalShear hW.contDiff contDiff_const
  set q : Space := !₂[3 / 4 * Real.cos t, s, -(3 / 4 * Real.sin t)]
  have hpt : ψ q = !₂[3 / 4 * Real.cos t, f s, -(3 / 4 * Real.sin t)] := by
    ext i; fin_cases i <;> simp [ψ, q, verticalShear, Canon.planeProj]
  have hd : ∀ z v : ℝ × ℝ, fderiv ℝ (Prod.map (id : ℝ → ℝ) f) z v = (v.1, deriv f z.2 * v.2) := by
    intro z v
    rw [((hasFDerivAt_id (𝕜 := ℝ) z.1).prodMap z
      (hf.differentiable (by simp)).differentiableAt.hasFDerivAt).fderiv]
    simp [Prod.map, fderiv_eq_smul_deriv, mul_comm]
  have hvec : fderiv ℝ ψ q (circlePt 1 t) = circlePt 1 t := by
    rw [fderiv_verticalShear_apply hW.contDiff contDiff_const, hd]
    ext i; fin_cases i <;> simp [circlePt, Canon.planeProj]
  rw [comp_apply, comp_apply, framed, framed, hW.space,
    tangentMap_comp_at _ (W.isPositiveEmbedding.2.1.mdifferentiableAt (by simp))
      (hsm.contMDiff.mdifferentiableAt (n := ∞) (by simp))]
  refine congrArg (tangentMap (𝓡 3) J W.space) (TotalSpace.ext hpt (heq_of_eq ?_))
  exact (DFunLike.congr_fun (Closure.differential_eq_fderiv _ _) _).trans hvec

omit [FiniteDimensional ℝ E] [IsManifold I ∞ F] [T2Space M] in
/-- Meridians at positive levels are outside the lower half of the box. -/
lemma IsSubWindow.disjoint_lower (hW : IsSubWindow W W' (Prod.map id lowerLevel))
    {T : Finset ℝ} (hT : ∀ τ ∈ T, 0 ≤ τ) :
    Disjoint (TotalSpace.proj '' (framed J W.space '' ⋃ τ ∈ T, meridianAt τ))
      (W'.space '' modelBox) := by
  rw [disjoint_left]
  rintro _ ⟨_, ⟨q, hq, rfl⟩, rfl⟩ ⟨v, hv, e⟩
  obtain ⟨τ, hτ, hq⟩ := mem_iUnion₂.1 hq
  rw [hW.space, comp_apply] at e
  have e1 := congrArg (fun z : Space => z 1) (W.isPositiveEmbedding.1.injective e)
  simp only [(axisRadiusSq_of_mem_meridianAt hq).2.1] at e1
  simp [verticalShear, Canon.planeProj] at e1
  linarith [hT τ hτ, lowerLevel_neg (v 1)]

/-- The middle level of the lower half is within three quarters. -/
lemma abs_lowerLevel_zero_lt : |lowerLevel 0| < 3 / 4 := by
  rw [abs_of_neg (lowerLevel_neg 0), lowerLevel, neg_neg]
  norm_num
  rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos _) (by norm_num)]
  linarith [Real.add_one_lt_exp (show (1 : ℝ) ≠ 0 by norm_num)]

variable {R : Type*} [Field R] (A : Rˣ) {δ : R} {n : ℕ} {x : Fin n → ℝ}

omit [FiniteDimensional ℝ E] [IsManifold I ∞ F] in
open TL in
/-- **One loop round a flat row is an element of the algebra.** For strands near the middle of the
box some element of the algebra, with the eigenvalue of the loop at the identity, gives the classes
of all looped flat rows: loops at any levels round a row act on its value as the power of the
element. -/
theorem exists_loopElement (hp : IsLineFibred I J p) (hx : StrictMono x)
    (hxs : ∀ i, |x i| < 1 / 16) :
    ∃ ℓ : TemperleyLieb δ n, idCoeff ℓ = loopEigen A n ∧
      ∀ (W : FibreWindow I o p) (C : Set (TangentBundle J M)), IsFlatRow W C x →
        ∀ val : TemperleyLieb δ n →ₗ[R] SkeinModule o R A,
        IsRowValue W C x val →
        ∀ τ : Finset ℝ, (∀ t ∈ τ, |t| < 3 / 4) → ∀ X, HoldsInBox W.space C (loopedRow x τ) X →
          SkeinModule.mk o R A X = val (ℓ ^ τ.card) := by
  obtain ⟨ι, hι, coef, T, D, c, hT, hexp⟩ := exists_loop_expansion o A x hx hxs
  refine ⟨loopEigen A n • 1 + ∑ i, (coef i * δ ^ c i) • End.of (diagram δ (D i)), ?_, ?_⟩
  · classical
    rw [map_add, map_smul, idCoeff_one, map_sum, Finset.sum_eq_zero fun i _ => ?_, add_zero,
      smul_eq_mul, mul_one]
    rw [map_smul, show idCoeff (End.of (diagram δ (D i))) = 0 from
      (idCoeff_diagram (D i)).trans (if_neg (hT i).2.2), smul_zero]
  set ℓ := loopEigen A n • (1 : TemperleyLieb δ n) +
    ∑ i, (coef i * δ ^ c i) • End.of (diagram δ (D i))
  suffices key : ∀ (j : ℕ) (W : FibreWindow I o p) (C : Set (TangentBundle J M)),
      IsFlatRow W C x → ∀ val : TemperleyLieb δ n →ₗ[R] SkeinModule o R A,
      IsRowValue W C x val →
      ∀ τ : Finset ℝ, τ.card = j → (∀ t ∈ τ, |t| < 3 / 4) →
      ∀ X, HoldsInBox W.space C (loopedRow x τ) X → SkeinModule.mk o R A X = val (ℓ ^ j) from
    fun W C h val hval τ hτ X hX => key _ W C h val hval τ rfl hτ X hX
  intro j
  induction j with
  | zero =>
    intro W C h val hval τ hτ _ X hX
    obtain rfl := Finset.card_eq_zero.1 hτ
    have hreal : Realises W C x (PlanarMatching.id n) 0 X := by
      refine ⟨_, isPlanarTangle_segments hx.injective (by norm_num : (-1 : ℝ) < 1), ?_, ?_⟩
      · intro z hz
        obtain ⟨-, i, hi⟩ := mem_segments.1 hz
        exact hi ▸ h.abs_lt i
      · refine hX.congr ?_
        rw [loopedRow_eq]
        simp only [Finset.notMem_empty, iUnion_of_empty, iUnion_empty, union_empty]
        exact inBox_planarLift_congr fun z _ hz =>
          ⟨fun hm => mem_segments.2 ⟨abs_le.1 hz.le, hm⟩, fun hm => (mem_segments.1 hm).2⟩
    rw [hval _ _ _ hreal, pow_zero, one_smul, pow_zero]
    exact congrArg val (diagram_id δ n)
  | succ j ih =>
    intro W C h val hval τ hτ hτb X hX
    obtain ⟨W₁, C₁, L₀, hW₁, h₁, hL₀, hL₀', H⟩ := h.exists_stack_halves hp
    have hφ := W.isPositiveEmbedding
    have hφ₁ := W₁.isPositiveEmbedding
    have hk : Injective upperLevel := (strictMono_of_deriv_pos deriv_upperLevel_pos).injective
    set T' := (someLevels j).image upperLevel
    have hT'card : T'.card = j := by
      rw [Finset.card_image_of_injective _ hk, (someLevels_spec j).1]
    have hT'pos : ∀ t ∈ T', 0 ≤ t := fun t ht => by
      obtain ⟨s, -, rfl⟩ := Finset.mem_image.1 ht
      exact (upperLevel_pos s).le
    have hT' : ∀ t ∈ T', |t| < 3 / 4 := fun t ht => by
      obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 ht
      obtain ⟨-, hs1⟩ := (someLevels_spec j).2 s hs
      rw [abs_of_pos (upperLevel_pos s), upperLevel]
      calc Real.exp (s - 1) ≤ Real.exp (-(3 / 4)) := Real.exp_le_exp.2 (by linarith)
        _ < 3 / 4 := by
          rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos _) (by norm_num)]
          linarith [Real.add_one_lt_exp (show (3 / 4 : ℝ) ≠ 0 by norm_num)]
    set l : ℝ := lowerLevel 0
    have hl : l ∉ T' := fun hm => (hT'pos l hm).not_gt (lowerLevel_neg 0)
    have hT₁ : ∀ t ∈ insert l T', |t| < 3 / 4 := fun t ht => by
      rcases Finset.mem_insert.1 ht with rfl | ht
      exacts [abs_lowerLevel_zero_lt, hT' t ht]
    have h1 : ∀ {T : Finset ℝ}, (∀ t ∈ T, |t| < 3 / 4) → ∀ t ∈ T, |t| < 1 := fun hT t ht =>
      (hT t ht).trans (by norm_num)
    rw [loopedRow_eq] at hX
    obtain ⟨X₁, hiso, hX₁⟩ := hX.exists_meridiansAt hφ (T' := insert l T')
      (fun q hq => by
        obtain ⟨⟨i, hi⟩, h2, -⟩ := hq
        rw [axisRadiusSq, h2, show q.1 0 = x i from hi]
        nlinarith [hxs i, sq_abs (x i), abs_nonneg (x i)])
      (by rw [Finset.card_insert_of_notMem hl, hT'card, hτ]) hτb hT₁
    rw [← loopedRow_eq] at hX₁
    obtain ⟨-, X₀, -, hX₀, -⟩ := hL₀.exists_loops A hφ
      (fun i => (hxs i).trans (by norm_num)) (T := T') (h1 hT') (o := o) (R := R)
    set Z := framed J W.space '' ⋃ t ∈ T', meridianAt t
    have hZ := hW₁.disjoint_lower hT'pos
    have hmid : framed J W.space '' meridianAt l = framed J W₁.space '' meridianAt 0 := by
      rw [hW₁.image_framed_meridianAt contDiff_lowerLevel]
    have hX₁' : HoldsInBox W₁.space (C₁ ∪ Z) (loopedRow x {0}) X₁ := by
      rw [loopedRow_eq, Finset.set_biUnion_singleton]
      refine hL₀'.add hZ (fun q hq => mem_modelBox_of_mem_meridianAt (by norm_num) hq) ?_
      rw [hX₁.support_loopedRow (h1 hT₁) hL₀, Finset.set_biUnion_insert, image_union, hmid]
      ac_rfl
    have hX₀' : HoldsInBox W₁.space (C₁ ∪ Z) (loopedRow x ∅) X₀ := by
      refine (hL₀'.add hZ (P := ∅) (fun q hq => hq.elim) ?_).congr (by simp [loopedRow_eq])
      rw [hX₀.support_loopedRow (h1 hT') hL₀]
      simp
    obtain ⟨-, La, -, hLa, -⟩ := hL₀'.exists_loops A hφ₁
      (fun i => (hxs i).trans (by norm_num)) (T := {0}) (by simp) (o := o) (R := R)
    obtain ⟨Y, hY, -⟩ := hexp W₁.space hφ₁ C₁ La L₀ hLa (hL₀'.congr (by simp [loopedRow_eq]))
    obtain ⟨X', hX', heq⟩ := hexp W₁.space hφ₁ (C₁ ∪ Z) X₁ X₀ hX₁' hX₀'
    have hstep : ∀ i, SkeinModule.mk o R A (X' i) =
        δ ^ c i • val (ℓ ^ j * End.of (diagram δ (D i))) := by
      intro i
      obtain ⟨W₂, C₂, hW₂, h₂, hYi, H₂⟩ := H (D i) (c i) (Y i) ⟨T i, (hT i).1, (hT i).2.1, hY i⟩
      set val₂ := δ ^ c i • val ∘ₗ LinearMap.mulRight R (End.of (diagram δ (D i)))
      have hlev : ∀ t ∈ someLevels j, |t| < 3 / 4 := fun t ht => by
        obtain ⟨h0, h4⟩ := (someLevels_spec j).2 t ht
        rw [abs_lt]; constructor <;> linarith
      have hval₂ : IsRowValue W₂ C₂ x val₂ := fun D' c' L' hL' => by
        rw [hval _ _ _ (H₂ D' c' L' hL')]
        show _ = δ ^ c' • δ ^ c i •
          val (HMul.hMul (α := TemperleyLieb δ n) (diagram δ D') (End.of (diagram δ (D i))))
        rw [diagram_mul, map_smul, smul_smul, smul_smul, ← pow_add, ← pow_add]
        congr 2
        omega
      have hXi : HoldsInBox W₂.space C₂ (loopedRow x (someLevels j)) (X' i) := by
        rw [loopedRow_eq, ← union_empty C₂]
        refine hYi.add (by simp) (fun q hq => ?_) ?_
        · obtain ⟨t, ht, hq⟩ := mem_iUnion₂.1 hq
          exact mem_modelBox_of_mem_meridianAt (h1 hlev t ht) hq
        · rw [(hX' i).2, (hY i).2, union_empty]
          simp only [Z, T', image_iUnion₂, hW₂.image_framed_meridianAt contDiff_upperLevel,
            Finset.set_biUnion_finset_image]
          ac_rfl
      exact ih W₂ C₂ h₂ val₂ hval₂ (someLevels j) (someLevels_spec j).1 hlev (X' i) hXi
    rw [sub_eq_iff_eq_add] at heq
    rw [SkeinModule.mk_eq_mk_of_isIsotopic hiso, heq,
      ih W C h val hval T' hT'card hT' X₀ hX₀, pow_succ, mul_add, Finset.mul_sum, map_add,
      map_sum, mul_smul_comm, mul_one, map_smul, add_comm]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hstep, mul_smul_comm, map_smul, smul_smul]

omit [FiniteDimensional ℝ E] [IsManifold I ∞ F] in
open TL in
/-- **A coloured loop round a flat row.** Along some loop a polynomial threads to the value of the
polynomial of one element of the algebra, which depends only on the positions of the strands. -/
theorem exists_loopThreading [J.Boundaryless] (hp : IsLineFibred I J p)
    (hx : StrictMono x) (hxs : ∀ i, |x i| < 1 / 16) :
    ∃ ℓ : TemperleyLieb δ n, idCoeff ℓ = loopEigen A n ∧
      ∀ (W : FibreWindow I o p) (C : Set (TangentBundle J M)), IsFlatRow W C x →
        ∀ val : TemperleyLieb δ n →ₗ[R] SkeinModule o R A,
        IsRowValue W C x val →
        ∀ P : Polynomial R, ∃ (G : FramedLink J M) (i : Fin G.numComponents)
          (Q : Fin G.numComponents → Polynomial R),
          Q i = P ∧ SkeinModule.threadEach o A G Q = val (Polynomial.aeval ℓ P) := by
  obtain ⟨ℓ, hℓ, hloop⟩ := exists_loopElement A hp hx hxs (o := o) (δ := δ)
  refine ⟨ℓ, hℓ, fun W C h val hval P => ?_⟩
  have hφ := W.isPositiveEmbedding
  obtain ⟨L₀, -, hL₀⟩ := h.exists_link
  have hlines : lineSet (Finset.univ.image x) = planarLift (rowLines x) := by
    ext q; simp [lineSet, planarLift, rowLines, eq_comm]
  obtain ⟨G, i, Q, T, N, hQ, hN, hsum⟩ := exists_threadEach_eq_sum hφ A
    (fun y hy => by
      obtain ⟨l, -, rfl⟩ := Finset.mem_image.1 hy
      linarith [hxs l]) hL₀ P
  refine ⟨G, i, Q, hQ, ?_⟩
  rw [hsum, Polynomial.aeval_def, Polynomial.eval₂_eq_sum, Polynomial.sum, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  obtain ⟨hc, hT, hk⟩ := hN k
  rw [hlines] at hk hL₀
  obtain ⟨La, Lr, ha, hr, e⟩ := hL₀.exists_loops A hφ (fun i => (hxs i).trans (by norm_num))
    (T := T k) (fun t ht => (hT t ht).trans (by norm_num)) (o := o) (R := R)
  rw [← Algebra.smul_def, map_smul, SkeinModule.mk_eq_mk_of_isIsotopic (hk.isIsotopic ha rfl), e,
    hloop W C h val hval (T k) hT Lr hr, hc]

end Skein.BoxAlgebra

end Canon
