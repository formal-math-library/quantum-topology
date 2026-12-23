import Canon.Other.Proofs.Lemmas.DiagramAlgebra.CapBeside
import Canon.Other.Proofs.Lemmas.Skein.BoxAlgebra.NarrowRealisation
import Canon.Other.Proofs.Lemmas.Skein.BoxAlgebra.RowValue
import Canon.Other.Proofs.Lemmas.Skein.Finiteness.BandReduction.NarrowTangle

/-!
# A cap and a cup apart

At a flat row of strands near the middle of the box a cap under a cup at any place is realised by
a narrowing tangle, the cap below the straight level and the cup above it.

## Main results

* `Canon.Skein.BoxAlgebra.IsFlatRow.exists_capLevel`
-/

noncomputable section

open Set Function Bundle
open scoped Manifold ContDiff

namespace Canon.Skein

open PlanarMatching in
/-- A tangle with the points of its sides counted otherwise. -/
theorem IsPlanarTangle.cast {m n m' n' : ℕ} {x : Fin m → ℝ} {y : Fin n → ℝ} {a b : ℝ}
    {T : Set (ℝ × ℝ)} {D : PlanarMatching m n} {c : ℕ} (h : IsPlanarTangle x y a b T D c)
    (hm : m = m') (hn : n = n') :
    IsPlanarTangle (x ∘ Fin.cast hm.symm) (y ∘ Fin.cast hn.symm) a b T (D.cast hm hn) c := by
  subst hm hn
  simpa [PlanarMatching.cast] using h

namespace BoxAlgebra

open LineKink (Space framed)
open Encircling

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H' M] [IsManifold J ∞ M]
  {o : ManifoldOrientation J M} {p : M → F} {W : FibreWindow I o p}
  {C : Set (TangentBundle J M)}

omit [FiniteDimensional ℝ E] [IsManifold I ∞ F] [T2Space M] in
/-- An increasing chart of a short interval holding just two neighbours of a narrow row takes the
standard row of two strands to them. -/
theorem IsFlatRow.exists_turn_chart (hp : IsLineFibred I J p) {k n : ℕ}
    {x : Fin (k + 2 + n) → ℝ} (h : IsFlatRow W C x) (hxs : ∀ i, |x i| < 1 / 16) :
    ∃ f : ℝ → ℝ, ContDiff ℝ ∞ f ∧ (∀ t, 0 < deriv f t) ∧
      (∀ j, f ((Fin.snoc (fun _ : Fin 1 => (-(1 / 32) : ℝ)) 0 : Fin 2 → ℝ) j) =
        x (Fin.castAdd n (Fin.natAdd k j))) ∧
      ∀ t, |f t| < 1 / 8 ∧ (∀ j, x (Fin.castAdd n (Fin.castAdd 2 j)) < f t) ∧
        ∀ j, f t < x (Fin.natAdd (k + 2) j) := by
  obtain ⟨L₀, hr₀, h₀, -⟩ := h.exists_isFlatOver hp
  obtain ⟨W₈, hW₈⟩ := exists_isSubWindow W (f := fun u => u / 8) (g := id)
    (contDiff_id.div_const _) contDiff_id
    (fun u => by rw [((hasDerivAt_id' u).div_const (8 : ℝ)).deriv]; norm_num) fun u => by simp
  have hsub := h₀.sub hW₈
  rw [show Prod.map (fun u => u / 8) id ⁻¹' rowLines x = rowLines (fun i => 8 * x i) by
    ext z
    refine exists_congr fun i => ?_
    simp only [Prod.map_fst]
    constructor <;> intro e <;> linarith] at hsub
  have hrow := hsub.isFlatRow hr₀ (fun i => by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8)]; linarith [hxs i])
    fun a b hab => mul_lt_mul_of_pos_left (h.strictMono hab) (by norm_num)
  obtain ⟨f₀, u, hf₀, hf₀', -, hu, hfu, hrange⟩ := hrow.exists_middle_chart one_pos
  set α := 32 * (u 1 - u 0)
  have hα : 0 < α := by linarith [hu (show (0 : Fin 2) < 1 by decide)]
  have hfd : ∀ t, HasDerivAt (fun t => f₀ (α * t + u 1) / 8)
      (deriv f₀ (α * t + u 1) * α / 8) t := fun t => by
    have := ((hf₀.differentiable (by simp) _).hasDerivAt).comp t
      (((hasDerivAt_id t).const_mul α).add_const (u 1))
    simp only [mul_one, id] at this
    exact this.div_const 8
  refine ⟨fun t => f₀ (α * t + u 1) / 8, (hf₀.comp (by fun_prop)).div_const _,
    fun t => by rw [(hfd t).deriv]; exact div_pos (mul_pos (hf₀' _) hα) (by norm_num),
    fun j => ?_, fun t => ?_⟩
  · have e := hfu j
    fin_cases j
    · show f₀ (α * -(1 / 32) + u 1) / 8 = _
      rw [show α * -(1 / 32) + u 1 = u 0 by simp only [α]; ring]
      simp at e ⊢
      linarith
    · show f₀ (α * 0 + u 1) / 8 = _
      rw [show α * 0 + u 1 = u 1 by ring]
      simp at e ⊢
      linarith
  · obtain ⟨h1, h2, h3⟩ := hrange (α * t + u 1)
    refine ⟨?_, fun j => ?_, fun j => ?_⟩
    · rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 8)]
      linarith
    · linarith [h2 j]
    · linarith [h3 j]

omit [FiniteDimensional ℝ E] [IsManifold I ∞ F] in
/-- **A cap below a cup.** At a narrow flat row a cap under a cup at any place is realised by a
narrowing tangle with the cap below the straight level and the cup above it. -/
theorem IsFlatRow.exists_capLevel (hp : IsLineFibred I J p) {n : ℕ} {x : Fin (n + 2) → ℝ}
    (h : IsFlatRow W C x) (hxs : ∀ i, |x i| < 1 / 16) (i : Fin (n + 1)) :
    ∃ (T : NarrowTangle x) (L : FramedLink J M),
      T.lowerMatching = PlanarMatching.capAt i ∧ T.upperMatching = PlanarMatching.cupAt i ∧
      L.IsRegularShadow I p ∧
      IsFlatOver W L (T.lower ∪ T.straight ∪ T.upper ∪ rowTails x) ∧ outsideBox W L = C := by
  obtain ⟨k, hk⟩ := i
  obtain ⟨m, rfl⟩ : ∃ m, n = k + m := ⟨n - k, by omega⟩
  have hN : k + 2 + m = k + m + 2 := by omega
  set x' := x ∘ Fin.cast hN with hx'
  have h' : IsFlatRow W C x' := h.cast hN
  have hxs' : ∀ j, |x' j| < 1 / 16 := fun j => hxs _
  obtain ⟨f, hf, hf', hfy, hrange⟩ := h'.exists_turn_chart hp hxs'
  set y₀ : Fin 2 → ℝ := Fin.snoc (fun _ : Fin 1 => (-(1 / 32) : ℝ)) 0
  have hy₀ : ∀ j, |y₀ j| < 1 := fun j => by fin_cases j <;> norm_num [y₀, Fin.snoc]
  have hfm : StrictMono f := strictMono_of_deriv_pos hf'
  obtain ⟨W', C', hrow, -, hglue, hbeside⟩ := h'.exists_beside hp hf hf' hy₀
    (Fin.strictMono_iff_lt_succ.2 fun j => by fin_cases j; norm_num [y₀, Fin.snoc])
    hfy fun t => ⟨(hrange t).1.trans (by norm_num), (hrange t).2⟩
  obtain ⟨l, w, lo, up, c₁, c₂, L, hw, hlw, hlo, hup, hwidth, hL⟩ := hrow.exists_turnTangles
  obtain ⟨hl1, hl2⟩ : -1 < l - w ∧ l + w < 1 :=
    ⟨by linarith [neg_abs_le l], by linarith [le_abs_self l]⟩
  -- the link over the window
  have hmid := (hlo.stack hl1 (show l - w < l + w by linarith) (fun j => j.elim0)
    (isPlanarTangle_empty _ _ _ _ (PlanarMatching.id 0))).stack (by linarith) hl2
      (fun j => j.elim0) hup
  rw [union_empty] at hmid
  have hR : Realises W' C' y₀ _ _ L := ⟨_, hmid, hwidth, hL⟩
  have hflat := hglue L _ ⟨hR.differential_support hrow hp, Realises.over_eq hmid hwidth hL hrow⟩
    (by obtain ⟨-, -, -, -, e⟩ := hR.exists_isFlatOver hp hrow; exact e)
  have hreg := hR.isRegularShadow hrow hp
  -- the outer strands
  set x₁ : Fin k → ℝ := fun j => x' (Fin.castAdd m (Fin.castAdd 2 j))
  set x₂ : Fin 2 → ℝ := fun j => x' (Fin.castAdd m (Fin.natAdd k j))
  set x₃ : Fin m → ℝ := fun j => x' (Fin.natAdd (k + 2) j)
  have hxx : Fin.append (Fin.append x₁ x₂) x₃ = x' := funext fun j =>
    Fin.addCases (fun j => Fin.addCases (fun j => by simp [x₁]) (fun j => by simp [x₂]) j)
      (fun j => by simp [x₃]) j
  set y : Fin (k + m) → ℝ :=
    Fin.append (Fin.append x₁ Fin.elim0) x₃ ∘ Fin.cast (show k + m = k + 0 + m by omega) with hy
  have hy' : y = Fin.append x₁ x₃ := funext fun j =>
    Fin.addCases (fun j => by
        rw [hy, Function.comp_apply, Fin.append_left,
          show Fin.cast _ (Fin.castAdd m j) = Fin.castAdd m (Fin.castAdd 0 j) from Fin.ext rfl,
          Fin.append_left, Fin.append_left])
      (fun j => by
        rw [hy, Function.comp_apply, Fin.append_right,
          show Fin.cast _ (Fin.natAdd k j) = Fin.natAdd (k + 0) j from Fin.ext rfl,
          Fin.append_right]) j
  have hmono : ∀ {a b}, a < b → x' a < x' b := fun hab => h'.strictMono hab
  have hyc : ∀ {s}, (∃ j, s = y j) ↔ (∃ j, s = x₁ j) ∨ ∃ j, s = x₃ j := fun {s} => by
    rw [hy']
    constructor
    · rintro ⟨j, rfl⟩
      induction j using Fin.addCases with
      | left j => exact .inl ⟨j, Fin.append_left ..⟩
      | right j => exact .inr ⟨j, Fin.append_right ..⟩
    · rintro (⟨j, rfl⟩ | ⟨j, rfl⟩)
      exacts [⟨_, (Fin.append_left ..).symm⟩, ⟨_, (Fin.append_right ..).symm⟩]
  have hyx : ∀ j, |y j| < 1 / 16 := fun j => by
    rcases hyc.1 ⟨j, rfl⟩ with ⟨i, e⟩ | ⟨i, e⟩ <;> rw [e] <;> exact hxs' _
  have hyn : ∀ {s}, (∃ j, s = y j) → ∀ t, f t ≠ s := fun {s} hs t => by
    rcases hyc.1 hs with ⟨j, rfl⟩ | ⟨j, rfl⟩
    exacts [((hrange t).2.1 j).ne', ((hrange t).2.2 j).ne]
  have hyN : ∀ {s}, (∃ j, s = y j) → ∃ j, s = x j := fun {s} hs => by
    rcases hyc.1 hs with ⟨j, rfl⟩ | ⟨j, rfl⟩ <;> exact ⟨_, rfl⟩
  -- a piece between straight strands
  have hseg : ∀ {e : ℕ} (z : Fin e → Fin (k + 2 + m)), Injective z → ∀ {a b : ℝ}, a < b →
      IsPlanarTangle (fun j => x' (z j)) (fun j => x' (z j)) a b
        (⋃ j, graphPiece (fun _ => x' (z j)) a b) (PlanarMatching.id e) 0 :=
    fun {e} z hz {a b} hab => isPlanarTangle_segments (h'.strictMono.injective.comp hz) hab
  have hd₁ : ∀ {a b : ℝ} {T : Set (ℝ × ℝ)}, Disjoint (⋃ j, graphPiece (fun _ => x₁ j) a b)
      (Prod.map f id '' T) := fun {a b T} => disjoint_left.2 fun z hz hz' => by
    obtain ⟨-, j, hj⟩ := mem_segments.1 hz
    obtain ⟨v, -, rfl⟩ := hz'
    exact ((hrange v.1).2.1 j).ne' hj
  have hd₃ : ∀ {a b : ℝ} {T : Set (ℝ × ℝ)}, Disjoint
      ((⋃ j, graphPiece (fun _ => x₁ j) a b) ∪ Prod.map f id '' T)
      (⋃ j, graphPiece (fun _ => x₃ j) a b) := fun {a b T} => disjoint_left.2 fun z hz hz' => by
    obtain ⟨-, j, hj⟩ := mem_segments.1 hz'
    rcases hz with hz | ⟨v, -, rfl⟩
    · obtain ⟨-, i, hi⟩ := mem_segments.1 hz
      exact (hmono (show Fin.castAdd m (Fin.castAdd 2 i) < Fin.natAdd (k + 2) j from
        Fin.lt_def.2 (by simp; omega))).ne (hi.symm.trans hj)
    · exact ((hrange v.1).2.2 j).ne hj
  have hinj₁ : Injective fun j : Fin k => Fin.castAdd m (Fin.castAdd 2 j) :=
    (Fin.castAdd_injective _ _).comp (Fin.castAdd_injective _ _)
  have hlow := ((((hseg _ hinj₁ hl1).tensor (hlo.image (hf.continuous.prodMap continuous_id)
    (hfm.injective.prodMap injective_id) (x' := x₂) (y' := Fin.elim0)
    (fun j => Prod.ext (hfy j) rfl) (fun j => j.elim0) fun z hz => ⟨hz, id, id⟩) hd₁).tensor
      (hseg _ (Fin.natAdd_injective _ _) hl1) hd₃).cast hN (show k + 0 + m = k + m by omega))
  have hupp := ((((hseg _ hinj₁ hl2).tensor (hup.image (hf.continuous.prodMap continuous_id)
    (hfm.injective.prodMap injective_id) (x' := Fin.elim0) (y' := x₂)
    (fun j => j.elim0) (fun j => Prod.ext (hfy j) rfl) fun z hz => ⟨hz, id, id⟩) hd₁).tensor
      (hseg _ (Fin.natAdd_injective _ _) hl2) hd₃).cast (show k + 0 + m = k + m by omega) hN)
  rw [hxx, show x' ∘ Fin.cast hN.symm = x from funext fun j => by simp [x'],
    PlanarMatching.id_tensor_capAt_tensor_id] at hlow
  rw [hxx, show x' ∘ Fin.cast hN.symm = x from funext fun j => by simp [x'],
    PlanarMatching.id_tensor_cupAt_tensor_id] at hupp
  set lower := (⋃ j, graphPiece (fun _ => x₁ j) (-1) (l - w)) ∪ Prod.map f id '' lo ∪
    ⋃ j, graphPiece (fun _ => x₃ j) (-1) (l - w) with hlower
  set upper := (⋃ j, graphPiece (fun _ => x₁ j) (l + w) 1) ∪ Prod.map f id '' up ∪
    ⋃ j, graphPiece (fun _ => x₃ j) (l + w) 1 with hupper
  have hmem : ∀ {a b : ℝ} {S : Set (ℝ × ℝ)} {z : ℝ × ℝ},
      z ∈ (⋃ j, graphPiece (fun _ => x₁ j) a b) ∪ Prod.map f id '' S ∪
          ⋃ j, graphPiece (fun _ => x₃ j) a b ↔
        ((z.2 ∈ Icc a b ∧ ∃ j, z.1 = y j) ∨ z ∈ Prod.map f id '' S) := fun {a b S z} => by
    simp only [mem_union, mem_segments, hyc]
    tauto
  refine ⟨{
    level := l, width := w, middle := y, lower := lower, upper := upper,
    lowerMatching := _, upperMatching := _, lowerCircles := _, upperCircles := _,
    width_pos := hw, abs_level_lt := hlw, middle_strictMono := ?_, abs_middle_lt := hyx,
    isPlanarTangle_lower := hlow, isPlanarTangle_upper := hupp, abs_fst_le := ?_ },
    L, rfl, rfl, hreg, ?_, ?_⟩
  · rw [hy']
    intro a b hab
    have hlt : ∀ j, ∃ i : Fin (k + 2 + m), Fin.append x₁ x₃ j = x' i ∧
        (i : ℕ) = if (j : ℕ) < k then (j : ℕ) else j + 2 := fun j => by
      induction j using Fin.addCases with
      | left j => exact ⟨_, Fin.append_left .., by simp⟩
      | right j => exact ⟨_, Fin.append_right .., by simp; omega⟩
    obtain ⟨i, ei, hi⟩ := hlt a
    obtain ⟨j, ej, hj⟩ := hlt b
    rw [ei, ej]
    refine hmono (Fin.lt_def.2 ?_)
    have := Fin.lt_def.1 hab
    split_ifs at hi hj <;> omega
  · rintro z (hz | hz) <;> rcases hmem.1 hz with ⟨-, j, hj⟩ | ⟨v, -, rfl⟩
    all_goals first
      | exact hj ▸ (hyx j).le.trans (by norm_num)
      | exact (hrange v.1).1.le.trans (by norm_num)
  · refine ⟨hflat.fibred, hflat.over.trans
        (congrArg (fun S => framed J W.space '' planarLift S) ?_)⟩
    ext z
    constructor
    · rintro (⟨⟨i, hi⟩, hn⟩ | ⟨v, ⟨hv, hvs⟩, rfl⟩)
      · by_cases hz : 1 ≤ |z.2|
        · exact .inr ⟨hz, Fin.cast hN i, hi⟩
        obtain ⟨hza, hzb⟩ := _root_.abs_lt.1 (not_le.1 hz)
        have hzy : ∃ j, z.1 = y j := by
          refine hyc.2 ?_
          induction i using Fin.addCases with
          | left i =>
            induction i using Fin.addCases with
            | left i => exact .inl ⟨i, hi⟩
            | right i =>
              exact absurd ⟨(y₀ i, z.2), ⟨hy₀ i, not_le.1 hz⟩,
                Prod.ext ((hfy i).trans hi.symm) rfl⟩ hn
          | right i => exact .inr ⟨i, hi⟩
        rcases le_or_gt z.2 (l - w) with hb | hb
        · exact .inl (.inl (.inl (hmem.2 (.inl ⟨⟨hza.le, hb⟩, hzy⟩))))
        rcases le_or_gt (l + w) z.2 with ha | ha
        · exact .inl (.inr (hmem.2 (.inl ⟨⟨ha, hzb.le⟩, hzy⟩)))
        · exact .inl (.inl (.inr ⟨abs_le.2 ⟨by linarith, by linarith⟩, hzy⟩))
      · rcases hv with (hv | hv) | hv
        · exact .inl (.inl (.inl (hmem.2 (.inr ⟨v, hv, rfl⟩))))
        · exact .inl (.inr (hmem.2 (.inr ⟨v, hv, rfl⟩)))
        · exact absurd hv.1 (not_le.2 hvs.2)
    · have hout : ∀ {z : ℝ × ℝ}, (∃ j, z.1 = y j) →
          z ∈ rowLines x' \ Prod.map f id '' square ∪
            Prod.map f id '' ((lo ∪ up ∪ rowTails y₀) ∩ square) := fun {z} hz => by
        refine .inl ⟨?_, fun ⟨v, _, e⟩ => hyn hz v.1 (congrArg Prod.fst e)⟩
        rcases hyc.1 hz with ⟨j, hj⟩ | ⟨j, hj⟩ <;> exact ⟨_, hj⟩
      have htail : ∀ {z : ℝ × ℝ}, 1 ≤ |z.2| → (∃ j, z.1 = x' j) →
          z ∈ rowLines x' \ Prod.map f id '' square ∪
            Prod.map f id '' ((lo ∪ up ∪ rowTails y₀) ∩ square) := fun {z} h1 hz =>
        .inl ⟨hz, fun ⟨v, hv, e⟩ => hv.2.not_ge (by rw [← e] at h1; exact h1)⟩
      rintro (((hz | hz) | hz) | hz)
      · rcases hmem.1 hz with ⟨-, hy⟩ | ⟨v, hv, rfl⟩
        · exact hout hy
        obtain ⟨b0, b1⟩ := hlo.level_mem hv
        rcases b0.lt_or_eq with b0 | b0
        · exact .inr ⟨v, ⟨.inl (.inl hv), hwidth v (.inl hv),
            _root_.abs_lt.2 ⟨b0, by linarith⟩⟩, rfl⟩
        · obtain ⟨j, rfl⟩ := hlo.eq_low hl1 hv b0.symm
          exact htail (by norm_num) ⟨_, hfy j⟩
      · exact hout hz.2
      · rcases hmem.1 hz with ⟨-, hy⟩ | ⟨v, hv, rfl⟩
        · exact hout hy
        obtain ⟨b0, b1⟩ := hup.level_mem hv
        rcases b1.lt_or_eq with b1 | b1
        · exact .inr ⟨v, ⟨.inl (.inr hv), hwidth v (.inr hv),
            _root_.abs_lt.2 ⟨by linarith, b1⟩⟩, rfl⟩
        · obtain ⟨j, rfl⟩ := hup.eq_high hl2 hv b1
          exact htail (by norm_num) ⟨_, hfy j⟩
      · obtain ⟨h1, j, hj⟩ := hz
        exact htail h1 ⟨Fin.cast hN.symm j, by simpa [x'] using hj⟩
  · obtain ⟨-, -, -, -, e⟩ := (hbeside _ _ _ hR).exists_isFlatOver hp h'
    exact e

end BoxAlgebra

end Canon.Skein
