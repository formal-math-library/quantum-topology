/-
Lifts to hyperbolic space of maps of a truncation that keep the cusps.
-/
import Canon.Bridge.Proofs.Hyperbolic.Filling.Push
import Canon.Bridge.Proofs.Hyperbolic.Filling.Collars
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.CuspTruncation.Core
import Mathlib.Topology.Homotopy.Lifting

/-!
# Lifts of maps of a truncation that keep the cusps

A map of a truncation to a space containing the orbit space that is the inclusion below given
heights and keeps the band of each cusp in the end of the cusp is, on the open core, homotopic to
the inclusion through maps with these properties: in the coordinates of an end, the torus
coordinate is pulled down the band and the height is interpolated. So it lifts to hyperbolic
space, commuting with the group, fixed below the heights, and carrying the part of a horoball in
the band into the horoball, high when the band is nearly at its top.

## Main results

* `SpineCalculus.exists_coreHomotopy`: the homotopy.
* `SpineCalculus.exists_coreLift`: the lift.
-/

noncomputable section

open Set Function Topology
open scoped MatrixGroups unitInterval

namespace SpineCalculus

open Canon Canon.UpperHalfSpace3 Canon.IsHoroballTruncationBy

variable {ι M₀ : Type*} [Finite ι] [TopologicalSpace M₀]
  {Γ : Subgroup (UpperHalfSpace3 ≃ᵢ UpperHalfSpace3)} {g : ι → SL(2, ℂ)} {h : ι → ℝ}
  {a b : ι → ℂ} {j : M₀ → MulAction.orbitRel.Quotient Γ UpperHalfSpace3} {e : ι → Torus → M₀}
  {η : ι → ℝ} {E : ι → Torus × ℝ → MulAction.orbitRel.Quotient Γ UpperHalfSpace3}
  {N : Type*} [TopologicalSpace N]
  {f : MulAction.orbitRel.Quotient Γ UpperHalfSpace3 → N} (hf : IsEmbedding f)
  (hE : IsCuspEnds g h a b j e η E) {Φ : C(M₀, N)} {c : ι → ℝ} (hc : ∀ i, η i < c i)
  (hch : ∀ i, c i < h i)
  (hlow : ∀ x, j x ∉ ⋃ i, E i '' {p | c i < p.2} → Φ x = f (j x))
  (hband : ∀ i x p, j x = E i p → c i ≤ p.2 → p.2 < h i → Φ x ∈ f '' (E i '' {q | c i ≤ q.2}))

include hf hE hc hch hlow hband in
/-- The map, read on the open core as a map to the orbit space, is joined to the inclusion by a
homotopy that is constant below the heights and, in the band of a cusp, runs in the coordinates of
its end above the height, the height being interpolated. -/
theorem exists_coreHomotopy (hj : IsEmbedding j) :
    ∃ K : C(I × openCore h E, MulAction.orbitRel.Quotient Γ UpperHalfSpace3),
      (∀ y : openCore h E, K (0, y) = y) ∧ (∀ (y : openCore h E) x, j x = y →
        f (K (1, y)) = Φ x) ∧
      (∀ s (y : openCore h E), y.1 ∉ ⋃ i, E i '' {p | c i < p.2} →
        K (s, y) = y) ∧
      ∀ i (p : Torus × ℝ) (hp : E i p ∈ openCore h E), c i ≤ p.2 →
        ∃ γ : C(I, Torus × ℝ), γ 0 = p ∧ (∀ s, c i ≤ (γ s).2) ∧
          ∀ s, K (s, ⟨E i p, hp⟩) = E i (γ s) := by
  classical
  let Q := MulAction.orbitRel.Quotient Γ UpperHalfSpace3
  -- the map on each band, in the coordinates of the end
  have hmem : ∀ i (x : Torus × Ico (c i) (h i)), E i (x.1, x.2) ∈ range j := fun i x =>
    (hE.mem_range_iff ((hc i).trans_le x.2.2.1)).2 x.2.2.2.le
  have hjE : ∀ i, Continuous fun x : Torus × Ico (c i) (h i) =>
      (⟨E i (x.1, x.2), hmem i x⟩ : range j) := fun i =>
    ((hE.continuousOn_end i).comp_continuous (by fun_prop)
      fun x => (hc i).trans_le x.2.2.1).subtype_mk _
  let pre : ∀ i, C(Torus × Ico (c i) (h i), M₀) := fun i =>
    ⟨fun x => hj.toHomeomorph.symm ⟨_, hmem i x⟩, hj.toHomeomorph.symm.continuous.comp (hjE i)⟩
  have hpre : ∀ i x, j (pre i x) = E i (x.1, x.2) := fun i x =>
    congrArg Subtype.val (hj.toHomeomorph.apply_symm_apply _)
  have hran : ∀ i x, Φ (pre i x) ∈ f '' (E i '' {q | c i ≤ q.2}) := fun i x =>
    hband i _ (x.1, x.2) (hpre i x) x.2.2.1 x.2.2.2
  let u : ∀ i, C(Torus × Ico (c i) (h i), Q) := fun i =>
    ⟨fun x => hf.toHomeomorph.symm ⟨_, image_subset_range _ _ (hran i x)⟩,
      hf.toHomeomorph.symm.continuous.comp ((Φ.continuous.comp (pre i).continuous).subtype_mk _)⟩
  have hu : ∀ i x, f (u i x) = Φ (pre i x) := fun i x =>
    congrArg Subtype.val (hf.toHomeomorph.apply_symm_apply _)
  have hu' : ∀ i x, u i x ∈ E i '' {q | (η i + c i) / 2 < q.2} := fun i x => by
    obtain ⟨_, ⟨q, hq, rfl⟩, hqx⟩ := hran i x
    rw [show u i x = E i q from hf.injective ((hu i x).trans hqx.symm)]
    exact mem_image_of_mem _ (show (η i + c i) / 2 < q.2 by
      linarith [show c i ≤ q.2 from hq, hc i])
  choose P hP using fun i => hE.exists_coordinates_of_mem_end (u i)
    (c := (η i + c i) / 2) (by linarith [hc i]) (hu' i)
  have hPc : ∀ i x, c i ≤ (P i x).2 := fun i x => by
    obtain ⟨_, ⟨q, hq, rfl⟩, hqx⟩ := hran i x
    exact ((hE.mem_image_iff (show η i < (P i x).2 by linarith [(hP i x).1, hc i])
      fun r (hr : c i ≤ r.2) => (hc i).trans_le hr).1
        ⟨q, hq, hf.injective (by rw [(hP i x).2, hu, hqx])⟩).2
  have hinj : ∀ i (p q : Torus × ℝ), η i < p.2 → η i < q.2 → E i p = E i q → p = q :=
    fun i p q hp hq he => by
    have := hE.isOpenEmbedding.injective (a₁ := ⟨i, p, hp⟩) (a₂ := ⟨i, q, hq⟩) he
    exact congrArg Subtype.val (eq_of_heq (Sigma.mk.inj_iff.1 this).2)
  have hbot : ∀ i z, P i (z, ⟨c i, le_rfl, hch i⟩) = (z, c i) := fun i z => by
    have hne : j (pre i (z, ⟨c i, le_rfl, hch i⟩)) ∉ ⋃ k, E k '' {p | c k < p.2} := fun hm => by
      rw [hpre] at hm
      obtain ⟨k, hk⟩ := mem_iUnion.1 hm
      obtain ⟨rfl, h2⟩ := (hE.mem_image_iff (hc i) fun q hq => (hc k).trans hq).1 hk
      exact lt_irrefl (c i) h2
    refine hinj i _ _ ((hc i).trans_le (hPc i _)) (hc i) (hf.injective ?_)
    rw [(hP i _).2, hu, hlow _ hne, hpre]
  let γ : ∀ i, I × (Torus × Ico (c i) (h i)) → Torus × ℝ := fun i x =>
    ((P i (x.2.1, ⟨c i + (x.1 : ℝ) * ((x.2.2 : ℝ) - c i),
        le_add_of_nonneg_right (mul_nonneg x.1.2.1 (sub_nonneg.2 x.2.2.2.1)),
        (add_le_of_le_sub_left (mul_le_of_le_one_left (sub_nonneg.2 x.2.2.2.1) x.1.2.2)).trans_lt
          x.2.2.2.2⟩)).1,
      (1 - (x.1 : ℝ)) * x.2.2 + (x.1 : ℝ) * (P i x.2).2)
  have hγc : ∀ i, Continuous (γ i) := fun i =>
    (continuous_fst.comp ((P i).continuous.comp (by fun_prop))).prodMk
      (((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
        (continuous_subtype_val.comp (continuous_snd.comp continuous_snd))).add
        ((continuous_subtype_val.comp continuous_fst).mul
          (continuous_snd.comp ((P i).continuous.comp continuous_snd))))
  have hγge : ∀ i x, c i ≤ (γ i x).2 := fun i x => by
    show c i ≤ (1 - (x.1 : ℝ)) * x.2.2 + (x.1 : ℝ) * (P i x.2).2
    nlinarith [mul_le_mul_of_nonneg_left x.2.2.2.1 (sub_nonneg.2 x.1.2.2),
      mul_le_mul_of_nonneg_left (hPc i x.2) x.1.2.1]
  -- the homotopy, by cases
  let band : ι → Set (openCore h E) := fun i =>
    Subtype.val ⁻¹' (E i '' {p | c i ≤ p.2})
  have hcoord : ∀ i (y : band i), ∃ x : Torus × Ico (c i) (h i), E i (x.1, x.2) = y.1.1 := by
    intro i y
    obtain ⟨p, hp, hpy⟩ := y.2
    exact ⟨(p.1, ⟨p.2, hp, (cuspEnd_mem_openCore_iff hE ((hc i).trans_le hp)).1
      (by rw [hpy]; exact y.1.2)⟩), hpy⟩
  choose co hco using hcoord
  have hcoc : ∀ i, Continuous (co i) := fun i => by
    have hemb : IsEmbedding fun x : {x : Torus × ℝ // η i < x.2} => E i x.1 :=
      (hE.isOpenEmbedding.comp (IsOpenEmbedding.sigmaMk (i := i))).isEmbedding
    have hfst : Continuous fun y : band i =>
        (⟨((co i y).1, ((co i y).2 : ℝ)), (hc i).trans_le (co i y).2.2.1⟩ :
          {x : Torus × ℝ // η i < x.2}) := hemb.continuous_iff.2
      (by simpa only [Function.comp_def, hco] using
        continuous_subtype_val.comp continuous_subtype_val)
    exact (continuous_fst.comp (continuous_subtype_val.comp hfst)).prodMk
      ((continuous_snd.comp (continuous_subtype_val.comp hfst)).subtype_mk _)
  let K : I × openCore h E → Q := fun x =>
    if hx : ∃ i, x.2 ∈ band i then E hx.choose (γ hx.choose (x.1, co _ ⟨x.2, hx.choose_spec⟩))
    else x.2
  have hKband : ∀ i (x : I × openCore h E) (hx : x.2 ∈ band i),
      K x = E i (γ i (x.1, co i ⟨x.2, hx⟩)) := fun i x hx => by
    have hex : ∃ i, x.2 ∈ band i := ⟨i, hx⟩
    show dite _ _ _ = _
    rw [dif_pos hex]
    have hk : ∀ k (hk : x.2 ∈ band k), k = i →
        E k (γ k (x.1, co k ⟨x.2, hk⟩)) = E i (γ i (x.1, co i ⟨x.2, hx⟩)) := by
      rintro k hk rfl; rfl
    refine hk _ hex.choose_spec ?_
    obtain ⟨p, hp, hpx⟩ := hx
    exact ((hE.mem_image_iff ((hc i).trans_le hp)
      fun q (hq : c hex.choose ≤ q.2) => (hc hex.choose).trans_le hq).1
        (hpx ▸ hex.choose_spec)).1.symm
  have hγbot : ∀ i s (x : Torus × Ico (c i) (h i)), (x.2 : ℝ) = c i → γ i (s, x) = (x.1, c i) :=
    fun i s x hx => by
    obtain ⟨z, t, ht⟩ := x
    obtain rfl : t = c i := hx
    show ((P i _).1, _) = _
    refine Prod.ext ?_ ?_
    · simp only [sub_self, mul_zero, add_zero, hbot]
    · show (1 - (s : ℝ)) * c i + (s : ℝ) * (P i (z, ⟨c i, ht⟩)).2 = c i
      rw [hbot]
      ring
  have hKout : ∀ x : I × openCore h E, x.2.1 ∉ ⋃ i, E i '' {p | c i < p.2} → K x = x.2 :=
    fun x hx => by
    by_cases hex : ∃ i, x.2 ∈ band i
    · obtain ⟨i, hi⟩ := hex
      have h1 := hco i ⟨x.2, hi⟩
      have hle : ((co i ⟨x.2, hi⟩).2 : ℝ) = c i :=
        le_antisymm (not_lt.1 fun hlt => hx (mem_iUnion.2 ⟨i, _, hlt, h1⟩)) (co i ⟨x.2, hi⟩).2.2.1
      rw [hKband i x hi, hγbot i _ _ hle, ← h1, hle]
    · exact dif_neg hex
  have hKc : Continuous K := by
    let cover : Option ι → Set (I × openCore h E) := fun o => match o with
      | none => {x | x.2.1 ∉ ⋃ i, E i '' {p | c i < p.2}}
      | some i => {x | x.2 ∈ band i}
    refine (locallyFinite_of_finite cover).continuous (eq_univ_of_forall fun x => ?_) ?_ ?_
    · by_cases hx : x.2.1 ∈ ⋃ i, E i '' {p | c i < p.2}
      · obtain ⟨i, p, hp, hpx⟩ := mem_iUnion.1 hx
        exact mem_iUnion.2 ⟨some i, p, (show c i < p.2 from hp).le, hpx⟩
      · exact mem_iUnion.2 ⟨none, hx⟩
    · rintro (_ | i)
      · exact (isOpen_iUnion fun i => hE.isOpen_end (hc i).le).isClosed_compl.preimage
          (continuous_subtype_val.comp continuous_snd)
      · exact (hE.isClosed_image i (c i) (hc i)).preimage
          (continuous_subtype_val.comp continuous_snd)
    · rintro (_ | i)
      · exact (continuous_subtype_val.comp continuous_snd).continuousOn.congr fun x hx => hKout x hx
      · rw [continuousOn_iff_continuous_domRestrict]
        refine (((hE.continuousOn_end i).comp_continuous ((hγc i).comp
          ((continuous_fst.comp continuous_subtype_val).prodMk
            ((hcoc i).comp (((continuous_snd.comp continuous_subtype_val)).subtype_mk
              fun x => x.2)))) fun x => (hc i).trans_le (hγge i _)).congr fun x => ?_)
        exact (hKband i x.1 x.2).symm
  have hγ0 : ∀ i (x : Torus × Ico (c i) (h i)), γ i (0, x) = (x.1, (x.2 : ℝ)) := fun i x => by
    refine Prod.ext ?_ ?_
    · show (P i _).1 = x.1
      simp only [Icc.coe_zero, zero_mul, add_zero, hbot]
    · show (1 - ((0 : I) : ℝ)) * (x.2 : ℝ) + ((0 : I) : ℝ) * (P i x).2 = x.2
      simp
  have hγ1 : ∀ i (x : Torus × Ico (c i) (h i)), γ i (1, x) = P i x := fun i x => by
    refine Prod.ext ?_ ?_
    · show (P i _).1 = (P i x).1
      simp [show (⟨(x.2 : ℝ), x.2.2⟩ : Ico (c i) (h i)) = x.2 from rfl]
    · show (1 - ((1 : I) : ℝ)) * (x.2 : ℝ) + ((1 : I) : ℝ) * (P i x).2 = (P i x).2
      simp
  refine ⟨⟨K, hKc⟩, fun y => ?_, fun y x hx => ?_, fun s y hy => hKout (s, y) hy,
    fun i p hp hcp => ?_⟩
  · show K (0, y) = y
    by_cases hex : ∃ i, y ∈ band i
    · obtain ⟨i, hi⟩ := hex
      rw [hKband i (0, y) hi, hγ0, hco i ⟨y, hi⟩]
    · exact dif_neg hex
  · show f (K (1, y)) = _
    by_cases hex : ∃ i, y ∈ band i
    · obtain ⟨i, hi⟩ := hex
      rw [hKband i (1, y) hi, hγ1, (hP i _).2, hu]
      exact congrArg Φ (hj.injective ((hpre i _).trans ((hco i ⟨y, hi⟩).trans hx.symm)))
    · have hy : y.1 ∉ ⋃ i, E i '' {p | c i < p.2} := fun hm => by
        obtain ⟨i, p, hp, hpy⟩ := mem_iUnion.1 hm
        exact hex ⟨i, p, (show c i < p.2 from hp).le, hpy⟩
      rw [hKout (1, y) hy, hlow x (hx ▸ hy), hx]
  · have hi : (⟨E i p, hp⟩ : openCore h E) ∈ band i := mem_image_of_mem _ hcp
    have hx : ((co i ⟨_, hi⟩).1, ((co i ⟨_, hi⟩).2 : ℝ)) = p :=
      hinj i _ p ((hc i).trans_le (co i _).2.2.1) ((hc i).trans_le hcp) (hco i _)
    exact ⟨⟨fun s => γ i (s, co i ⟨_, hi⟩), (hγc i).comp (by fun_prop)⟩,
      (hγ0 i _).trans hx, fun s => hγge i _, fun s => hKband i (s, _) hi⟩

include hf hE hc hch hlow hband in
/-- The map lifts from the part of hyperbolic space over the open core: a map commuting with the
group, fixed below the heights, which carries the part of the horoball of each cusp in the band
into the horoball, to above any given height near the top of the band. -/
theorem exists_coreLift (H : IsHoroballTruncationBy Γ g h a b j e)
    (hnear : ∀ i R, ∃ δ < h i, ∀ x p, j x = E i p → δ < p.2 → p.2 < h i →
      Φ x ∈ f '' (E i '' {q | R < q.2})) :
    ∃ G : C({q : UpperHalfSpace3 // H.proj q ∈ openCore h E}, UpperHalfSpace3),
      (∀ q x, j x = H.proj q.1 → f (H.proj (G q)) = Φ x) ∧
      (∀ q, H.proj q.1 ∉ ⋃ i, E i '' {p | c i < p.2} → G q = q.1) ∧
      (∀ (γ : Γ) q q', q'.1 = γ • q.1 → G q' = γ • G q) ∧
      ∀ i, (∀ q, c i ≤ ((g i)⁻¹ • q.1).height → c i ≤ ((g i)⁻¹ • G q).height) ∧
        ∀ R, ∃ δ < h i, ∀ q, δ < ((g i)⁻¹ • q.1).height → R < ((g i)⁻¹ • G q).height := by
  obtain ⟨K, hK0, hK1, hKout, hKpath⟩ := exists_coreHomotopy hf hE hc hch hlow hband H.isEmbedding
  have hU := H.isUniformizingGroup
  have := hU.properlyDiscontinuous
  have : IsCancelSMul Γ UpperHalfSpace3 :=
    isCancelSMul_iff_eq_one_of_smul_eq.2 hU.eq_one_of_smul_eq
  have hcov : IsCoveringMap H.proj :=
    (isQuotientCoveringMap_quotientMk_of_properlyDiscontinuousSMul :
      IsQuotientCoveringMap H.proj Γ).isCoveringMap
  let D := {q : UpperHalfSpace3 // H.proj q ∈ openCore h E}
  let KD : C(I × D, MulAction.orbitRel.Quotient Γ UpperHalfSpace3) :=
    ⟨fun x => K (x.1, ⟨H.proj x.2.1, x.2.2⟩), K.continuous.comp (continuous_fst.prodMk
      ((H.continuous_proj.comp (continuous_subtype_val.comp continuous_snd)).subtype_mk _))⟩
  let inc : C(D, UpperHalfSpace3) := ⟨Subtype.val, continuous_subtype_val⟩
  have h0 : ∀ q, KD (0, q) = H.proj (inc q) := fun q => hK0 _
  let L := hcov.liftHomotopy KD inc h0
  have hLf : ∀ s q, H.proj (L (s, q)) = KD (s, q) := fun s q =>
    congrFun (hcov.liftHomotopy_lifts KD inc h0) (s, q)
  have hL0 : ∀ q, L (0, q) = q.1 := fun q => hcov.liftHomotopy_zero KD inc h0 q
  have huniq : ∀ (Λ : I → UpperHalfSpace3) (q : D), Continuous Λ → Λ 0 = q.1 →
      (∀ s, H.proj (Λ s) = KD (s, q)) → ∀ s, L (s, q) = Λ s := fun Λ q hΛ hΛ0 hΛf s =>
    congrFun (hcov.eq_of_comp_eq (g₁ := fun s => L (s, q)) (g₂ := Λ)
      (L.continuous.comp (by fun_prop)) hΛ
      (funext fun s => (hLf s q).trans (hΛf s).symm) 0 ((hL0 q).trans hΛ0.symm)) s
  -- the explicit lift in a horoball
  have hhoro : ∀ i (q : D), c i ≤ ((g i)⁻¹ • q.1).height → ∃ (p : Torus × ℝ) (_ : η i < p.2),
      E i p = H.proj q.1 ∧ p.2 = ((g i)⁻¹ • q.1).height ∧
      ∃ y : Torus × ℝ, c i ≤ y.2 ∧ E i y = H.proj (L (1, q)) ∧
        ((g i)⁻¹ • L (1, q)).height = y.2 := fun i q hq => by
    obtain ⟨v, hv, -⟩ := H.existsUnique_coordinates i ((g i)⁻¹ • q.1).base
    have hpos : η i < ((g i)⁻¹ • q.1).height := (hc i).trans_le hq
    have hEq : E i ((Circle.exp (2 * Real.pi * v.1), Circle.exp (2 * Real.pi * v.2)),
        ((g i)⁻¹ • q.1).height) = H.proj q.1 := by
      rw [hE.apply_eq i v.1 v.2 _ hpos hv, smul_inv_smul]
      rfl
    obtain ⟨γ, hγ0, hγc, hγK⟩ := hKpath i _ (hEq.symm ▸ q.2) hq
    refine ⟨_, hpos, hEq, rfl, γ 1, hγc 1, ?_⟩
    let c₁ : C(I, Circle) := ⟨fun s => (γ s).1.1, by fun_prop⟩
    let c₂ : C(I, Circle) := ⟨fun s => (γ s).1.2, by fun_prop⟩
    have e₁ : c₁ 0 = Circle.exp (2 * Real.pi * v.1) := congrArg (fun p : Torus × ℝ => p.1.1) hγ0
    have e₂ : c₂ 0 = Circle.exp (2 * Real.pi * v.2) := congrArg (fun p : Torus × ℝ => p.1.2) hγ0
    let θ₁ := Circle.isCoveringMap_exp.liftPath c₁ _ e₁
    let θ₂ := Circle.isCoveringMap_exp.liftPath c₂ _ e₂
    have f₁ : ∀ s, Circle.exp (θ₁ s) = c₁ s :=
      congrFun (Circle.isCoveringMap_exp.liftPath_lifts c₁ _ e₁)
    have f₂ : ∀ s, Circle.exp (θ₂ s) = c₂ s :=
      congrFun (Circle.isCoveringMap_exp.liftPath_lifts c₂ _ e₂)
    let p : I → UpperHalfSpace3 := fun s =>
      ⟨((θ₁ s / (2 * Real.pi) : ℝ) : ℂ) * a i + ((θ₂ s / (2 * Real.pi) : ℝ) : ℂ) * b i, (γ s).2,
        (hE.eta_pos i).trans ((hc i).trans_le (hγc s))⟩
    have hp : Continuous fun s => g i • p s :=
      (continuous_const_smul (g i)).comp
        (UpperHalfSpace3.continuous_mk (by fun_prop) (by fun_prop) _)
    have hproj : ∀ s, H.proj (g i • p s) = E i (γ s) := fun s => by
      refine (hE.apply_eq i _ _ (p s) ((hc i).trans_le (hγc s)) rfl).symm.trans
        (congrArg (E i) (Prod.ext (Prod.ext ?_ ?_) rfl))
      · show Circle.exp (2 * Real.pi * (θ₁ s / (2 * Real.pi))) = c₁ s
        rw [mul_div_cancel₀ _ Real.two_pi_pos.ne', f₁]
      · show Circle.exp (2 * Real.pi * (θ₂ s / (2 * Real.pi))) = c₂ s
        rw [mul_div_cancel₀ _ Real.two_pi_pos.ne', f₂]
    have hKD : ∀ s, H.proj (g i • p s) = KD (s, q) := fun s => by
      rw [hproj, ← hγK s]
      exact congrArg (fun y => K (s, y)) (Subtype.ext hEq)
    have hp0 : g i • p 0 = q.1 := by
      refine eq_inv_smul_iff.1 (Canon.UpperHalfSpace3.ext ?_ ?_)
      · show ((θ₁ 0 / (2 * Real.pi) : ℝ) : ℂ) * a i + ((θ₂ 0 / (2 * Real.pi) : ℝ) : ℂ) * b i = _
        rw [show θ₁ 0 = 2 * Real.pi * v.1 from Circle.isCoveringMap_exp.liftPath_zero c₁ _ e₁,
          show θ₂ 0 = 2 * Real.pi * v.2 from Circle.isCoveringMap_exp.liftPath_zero c₂ _ e₂,
          mul_div_cancel_left₀ _ Real.two_pi_pos.ne', mul_div_cancel_left₀ _ Real.two_pi_pos.ne',
          hv]
      · exact congrArg Prod.snd hγ0
    have hL1 := huniq (fun s => g i • p s) q hp hp0 hKD 1
    exact ⟨(hproj 1).symm.trans (congrArg H.proj hL1.symm), by rw [hL1, inv_smul_smul]⟩
  refine ⟨⟨fun q => L (1, q), L.continuous.comp (by fun_prop)⟩, fun q x hx => ?_, fun q hq => ?_,
    fun γ q q' hqq' => ?_, fun i => ⟨fun q hq => ?_, fun R => ?_⟩⟩
  · show f (H.proj (L (1, q))) = _
    rw [hLf]
    exact hK1 _ x hx
  · exact huniq (fun _ => q.1) q continuous_const rfl
      (fun s => (hKout s ⟨H.proj q.1, q.2⟩ hq).symm) 1
  · refine huniq (fun s => γ • L (s, q)) q'
      ((continuous_const_smul γ).comp (L.continuous.comp (by fun_prop)))
      (show γ • L (0, q) = q'.1 by rw [hL0, hqq']) (fun s => ?_) 1
    rw [H.proj_eq_proj.2 ⟨γ, rfl⟩, hLf]
    exact congrArg (fun y => K (s, y)) (Subtype.ext (H.proj_eq_proj.2 ⟨γ, hqq'.symm⟩).symm)
  · obtain ⟨p, -, -, -, y, hy, -, hyq⟩ := hhoro i q hq
    show c i ≤ ((g i)⁻¹ • L (1, q)).height
    rw [hyq]
    exact hy
  · obtain ⟨δ, hδ, hδR⟩ := hnear i (max R (η i))
    refine ⟨max δ (c i), max_lt hδ (hch i), fun q hq => ?_⟩
    obtain ⟨p, hp, hpq, hpt, y, hy, hyE, hyq⟩ := hhoro i q ((le_max_right _ _).trans hq.le)
    show R < ((g i)⁻¹ • L (1, q)).height
    rw [hyq]
    have hpc : E i p ∈ openCore h E := hpq.symm ▸ q.2
    have hph := (cuspEnd_mem_openCore_iff hE hp).1 hpc
    obtain ⟨x, hx⟩ : E i p ∈ range j := (hE.mem_range_iff hp).2 hph.le
    obtain ⟨_, ⟨r, hr, rfl⟩, hrx⟩ := hδR x p hx (hpt ▸ (le_max_left _ _).trans_lt hq) hph
    have h1 : f (E i y) = Φ x := by
      rw [hyE, hLf]
      exact hK1 _ x (hx.trans hpq)
    obtain ⟨-, hmem⟩ := (hE.mem_image_iff ((hc i).trans_le hy)
      (S := {q | max R (η i) < q.2}) fun r' hr' => (le_max_right R (η i)).trans_lt hr').1
      ⟨r, hr, hf.injective (hrx.trans h1.symm)⟩
    exact (le_max_left R (η i)).trans_lt hmem

end SpineCalculus

end
