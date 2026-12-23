import Canon.Lemmas.Published5.FramedBordColimit
import Canon.Lemmas.Published5.RegularHeight
import Canon.Published5.BordFF
import Canon.Published5.BordFramedFunction.Sanity

/-!
# Tests for the bordism category with framed functions
-/

namespace Published5.BordFFSanity

open Set Manifold CategoryTheory Opposite
open scoped Manifold ContDiff Simplicial
open HigherBord HigherTangle BordFramedFunctionSanity

noncomputable section

variable {n r : ℕ} {k k' : ℤ} {X : (Fin (n + 1) → SimplexCategory)ᵒᵖ} {L : SimplexCategoryᵒᵖ}

/-! ### Functions that can be cut -/

section Cut

variable {m d l : ℕ} {k : Fin (d + 1) → ℕ} {σ : PBordSimplex r m (d + 1) k l} {s : ExtSimplex l}

/-- Over the intervals of every direction, at which bordisms are cut, the functions are the
height. -/
theorem eq_height_of_mem_interval (σ : FramedBordSimplex r m d univ k l) (i : Fin (d + 1))
    (j : Fin (k i + 1)) (b : fibre σ.toPBordSimplex.M s)
    (hb : b.1 (Sum.inr i) ∈ Icc ((σ.toPBordSimplex.I i).a j s) ((σ.toPBordSimplex.I i).b j s)) :
    (σ.framedFunction s).toFun b = height b.1 := (σ.isCut s).eq_height i j b hb

/-- If a bordism has only one interval in some direction, which then covers it, then the height is
the only framed function on it that can be cut. -/
theorem eq_of_level_eq_zero {i : Fin (d + 1)} (hi : k i = 0) {F F' : BordFramedFunction σ s}
    (hF : IsCut σ s F.toFun) (hF' : IsCut σ s F'.toFun) :
    F.toFun = F'.toFun ∧ F.frame = F'.frame := by
  have h1 : ∀ b : fibre σ.M s, b.1 (Sum.inr i) ∈ Icc ((σ.I i).a 0 s) ((σ.I i).b 0 s) := fun b => by
    have h := σ.subset_box _ b.2 i
    rw [show Fin.last (k i) = 0 from Fin.ext hi] at h
    exact ⟨h.1.le, h.2.le⟩
  exact ⟨funext fun b => (hF.eq_height i 0 b (h1 b)).trans (hF'.eq_height i 0 b (h1 b)).symm,
    funext fun b => funext fun n => (frame_eq_zero_of_end F (.inl (h1 b).2) n).trans
      (frame_eq_zero_of_end F' (.inl (h1 b).2) n).symm⟩

/-- The function `t³` on an interval is a framed function, but it cannot be cut beyond the ends,
where it is not the height. -/
theorem not_isCut_cubed {f : fibre (intervalBord l).M s → ℝ} (hf : ∀ b, f b = height b.1 ^ 3) :
    ¬ IsCut (intervalBord l) s f := fun h => by
  have hb : height (boxEquiv 0 !₂[3 / 2]) = 3 / 2 := rfl
  have h1 := h.eq_height 0 1 ⟨boxEquiv 0 !₂[3 / 2], mem_fibre_intervalBord.2 (by norm_num [hb])⟩
    ⟨(by norm_num : (1 : ℝ) ≤ 3 / 2), (by norm_num : (3 / 2 : ℝ) ≤ 2)⟩
  rw [hf, hb] at h1
  norm_num at h1

end Cut

/-! ### The simplices -/

/-- Every simplex comes from a family of bordisms in `ℝ^r × ℝ^(n+1)` with framed functions, for some
`r`. -/
theorem exists_stage (p : ((BordFF n).obj X).obj L) :
    ∃ r σ, ((FramedBord.ι univ r).app X).app L σ = p := FramedBord.exists_ι p

/-- Different families of bordisms with framed functions are different simplices. -/
theorem stage_injective : Function.Injective (((FramedBord.ι univ r).app X).app L) :=
  FramedBord.ι_injective r

/-- The forgetful functor takes a family of bordisms with framed functions to the family of
bordisms. -/
theorem forget_stage (σ : ((FramedBordV r (n + 1) n univ).obj X).obj L) :
    PBord.intervals (((BordFF.forget n).app X).app L (((FramedBord.ι univ r).app X).app L σ)) =
        σ.1.I ∧
      PBord.total (((BordFF.forget n).app X).app L (((FramedBord.ι univ r).app X).app L σ)) =
        Total.toInf '' σ.1.M := by
  have h : ((BordFF.forget n).app X).app L (((FramedBord.ι univ r).app X).app L σ) =
      ((FramedBordV.forget r (n + 1) n univ).app X).app L σ := by
    rw [← FramedBord.ι_forget]
    rfl
  rw [h]
  exact ⟨rfl, rfl⟩

/-! ### The morphisms below the top dimension -/

/-- The bordisms with framed functions and all steps of the index filtration have the same morphisms
below the top dimension as the bordisms. -/
theorem bijective_forget_of_len_eq_zero {i : Fin (n + 1)} (hi : (X.unop i).len = 0) (k : ℤ) :
    Function.Bijective (((TypicalBord.inclusion n k ≫ BordFF.forget n).app X).app L) := by
  refine ⟨fun p q h => ?_, fun ⟨⟨_, _⟩, r, σ, hI, hM⟩ => ?_⟩
  · obtain ⟨r, σ, τ, rfl, rfl⟩ := FramedBord.exists_ι₂ p q
    rw [FramedBord.ι_inclusion_forget, FramedBord.ι_inclusion_forget] at h
    have h1 : σ.toPBordSimplex = τ.toPBordSimplex := FramedBordSimplex.toPBordSimplex_eq_of_toInf
      (congrArg (·.1.1) h) (congrArg (·.1.2) h)
    obtain ⟨σ, F, hF, hK⟩ := σ
    obtain ⟨τ, G, hG, hK'⟩ := τ
    obtain rfl : σ = τ := h1
    have h2 := fun s => eq_of_level_eq_zero hi (hF s) (hG s)
    exact congrArg _ (FramedBordSimplex.ext_frame rfl (fun s _ _ _ => congrFun (h2 s).1 _)
      fun s _ _ _ _ => congrFun (congrFun (h2 s).2 _) _)
  · choose F hF hF' using fun s => exists_framedFunctionOn_height σ s fun b hb =>
      ⟨i, 0, (σ.subset_box _ hb i).1.le, by
        have h := (σ.subset_box _ hb i).2.le
        rwa [show Fin.last (X.unop i).len = 0 from Fin.ext hi] at h⟩
    have h1 := hasCompatibleFrames_of_isRegularPoint fun s b => by
      obtain ⟨φ, G, hG, h⟩ := hF' s b
      exact ⟨φ, G, hG 0, h⟩
    have h2 : ∀ s, (F s).IsOfClass {G | G.IsKTypical k} := fun s b => by
      obtain ⟨φ, G, hG, h⟩ := hF' s b
      exact ⟨φ, G, fun x hx => (hx (hG x)).elim, h⟩
    obtain ⟨τ, rfl, -⟩ := exists_framedBordSimplex_iff.2 ⟨F, hF, h1, h2⟩
    exact ⟨((FramedBord.ι _ r).app X).app L τ, (FramedBord.ι_inclusion_forget r τ).trans
      (Subtype.ext (Prod.ext hI hM))⟩

/-! ### The index filtration -/

/-- For `k > n` every framed function on an `(n+1)`-dimensional bordism is `k`-typical, so the step
is the whole space. -/
theorem isIso_inclusion (hk : (n : ℤ) < k) : IsIso (TypicalBord.inclusion n k) :=
  FramedBord.isIso_ofSubset _ fun G _ =>
    G.isKTypical_of_finrank_le (by rw [finrank_euclideanSpace_fin]; exact_mod_cast hk)

/-- For `k < 0` a `k`-typical function has no critical points, so these steps are all the same. -/
theorem isIso_ofLE_of_neg (h : k ≤ k') (hk' : k' < 0) : IsIso (TypicalBord.ofLE (n := n) h) :=
  FramedBord.isIso_ofSubset _ fun G hG x hx => by
    rcases hG x hx with ⟨-, h1⟩ | ⟨j, h1, -⟩ <;> omega

/-- The steps are contained in the whole space. -/
theorem inclusion_injective : Function.Injective (((TypicalBord.inclusion n k).app X).app L) :=
  FramedBord.ofSubset_injective _

/-- The steps are contained in each other. -/
theorem ofLE_inclusion (h : k ≤ k') :
    TypicalBord.ofLE h ≫ TypicalBord.inclusion n k' = TypicalBord.inclusion n k :=
  FramedBord.ofSubset_comp _ _

/-- The `k`-th step consists of the bordisms with `k`-typical framed functions. -/
theorem mem_range_inclusion_iff {p : ((BordFF n).obj X).obj L} :
    p ∈ range (((TypicalBord.inclusion n k).app X).app L) ↔
      ∃ (r : ℕ) (σ : FramedBordSimplex r (n + 1) n univ (fun i => (X.unop i).len) L.unop.len),
        ((FramedBord.ι univ r).app X).app L σ = p ∧ ∀ s, (σ.framedFunction s).IsTypical k := by
  have h1 := fun r ρ => congrArg (fun f => (f.app X).app L ρ)
    (FramedBord.ι_ofSubset r (subset_univ {G | G.IsKTypical k}))
  constructor
  · rintro ⟨q, rfl⟩
    obtain ⟨r, σ, rfl⟩ := FramedBord.exists_ι q
    exact ⟨r, σ.ofSubset (subset_univ _), (h1 r σ).symm, σ.isOfClass⟩
  · rintro ⟨r, σ, rfl, hσ⟩
    exact ⟨_, h1 r ⟨σ.toPBordSimplex, σ.framedFunction, σ.isCut, σ.isFramedFamily, hσ⟩⟩

/-! ### Bordisms of dimension one -/

/-- A bordism in `ℝ^r × ℝ` whose height has a `k`-typical framing is in the `k`-th step. -/
theorem mem_range_of_height {K : Fin (0 + 1) → SimplexCategory}
    {p : ((PBord (0 + 1) (0 + 1)).obj (op K)).obj (op ⦋0⦌)}
    {σ : PBordSimplex r (0 + 1) (0 + 1) (fun i => (K i).len) 0} (hI : σ.I = PBord.intervals p)
    (hM : Total.toInf '' σ.M = PBord.total p)
    (h : ∀ s, ∃ F : FramedFunctionOn 1 (fibre σ.M s), (∀ b, F.toFun b = height b.1) ∧
      F.IsOfClass {G | G.IsKTypical k}) :
    p ∈ range (((TypicalBord.inclusion 0 k ≫ BordFF.forget 0).app _).app _) := by
  choose F hF hF' using h
  obtain ⟨τ, rfl, -⟩ := exists_framedBordSimplex_iff.2
    ⟨F, hF, hasCompatibleFrames_of_discreteTopology F, hF'⟩
  exact ⟨((FramedBord.ι _ r).app _).app _ τ,
    (FramedBord.ι_inclusion_forget (X := op K) (L := op ⦋0⦌) r τ).trans (PBord.ext hI hM)⟩

/-- The simplices of a step over a simplex `p` of the space of bordisms are framed functions on a
bordism whose points have the same heights as those of `p`. -/
theorem exists_of_mem_range {K : Fin (0 + 1) → SimplexCategory}
    {p : ((PBord (0 + 1) (0 + 1)).obj (op K)).obj (op ⦋0⦌)}
    (h : p ∈ range (((TypicalBord.inclusion 0 k ≫ BordFF.forget 0).app _).app _)) :
    ∃ (r : ℕ) (σ : PBordSimplex r (0 + 1) (0 + 1) (fun i => (K i).len) 0),
      σ.I = PBord.intervals p ∧ Prod.snd '' σ.M = Prod.snd '' PBord.total p ∧
        ∀ s, ∃ F : BordFramedFunction σ s, F.IsTypical k := by
  obtain ⟨q, hq⟩ := h
  obtain ⟨r, σ, rfl⟩ := FramedBord.exists_ι q
  rw [FramedBord.ι_inclusion_forget] at hq
  exact ⟨r, σ.1, congrArg (·.1.1) hq,
    (image_image Prod.snd Total.toInf σ.1.M).symm.trans (congrArg (fun p => Prod.snd '' p.1.2) hq),
    fun s => ⟨σ.framedFunction s, σ.isOfClass s⟩⟩

/-- The cup, a bordism from the empty set to two points, has a framed function in the `k`-th step if
and only if `k ≥ 0`. -/
theorem mem_range_cup_iff {p : ((PBord (0 + 1) (0 + 1)).obj (op fun _ => ⦋1⦌)).obj (op ⦋0⦌)}
    (hI : PBord.intervals p = PBordSimplex.cup.I)
    (hM : PBord.total p = Total.toInf '' PBordSimplex.cup.M) :
    p ∈ range (((TypicalBord.inclusion 0 k ≫ BordFF.forget 0).app _).app _) ↔ 0 ≤ k := by
  constructor
  · intro h
    obtain ⟨r, σ, hI', hM', h⟩ := exists_of_mem_range h
    obtain ⟨F, hF⟩ := h (ExtSimplex.vertex 0)
    exact F.nonneg_of_cup (hI'.trans hI)
      ((hM.symm ▸ hM').trans (image_image Prod.snd Total.toInf PBordSimplex.cup.M)) hF
  · intro hk
    refine mem_range_of_height (σ := PBordSimplex.cup) hI.symm hM.symm fun s => ?_
    obtain ⟨F, hF, hF'⟩ := exists_framedFunctionOn_cup s
    exact ⟨F, hF, isTypical_mono (F := .ofHeight F hF) hk hF'⟩

/-- The cap, a bordism from two points to the empty set, has a framed function in the `k`-th step if
and only if `k ≥ 1`. -/
theorem mem_range_cap_iff {p : ((PBord (0 + 1) (0 + 1)).obj (op fun _ => ⦋3⦌)).obj (op ⦋0⦌)}
    (hI : PBord.intervals p = fun _ => capIntervals)
    (hM : PBord.total p = Total.toInf (r := 1) '' {x | (x.1, x.2.1) ∈ capSet}) :
    p ∈ range (((TypicalBord.inclusion 0 k ≫ BordFF.forget 0).app _).app _) ↔ 1 ≤ k := by
  constructor
  · intro h
    obtain ⟨r, σ, hI', hM', h⟩ := exists_of_mem_range h
    obtain ⟨F, hF⟩ := h (ExtSimplex.vertex 0)
    exact F.le_of_cap (hI'.trans hI) ((hM.symm ▸ hM').trans (image_image Prod.snd Total.toInf _)) hF
  · intro hk
    obtain ⟨σ, hσI, hσM⟩ := PBordSimplex.exists_cap
    refine mem_range_of_height (σ := σ) (hσI.trans hI.symm) (hM.symm ▸ hσM ▸ rfl) fun s => ?_
    obtain ⟨F, hF, hF', -⟩ := exists_framedFunctionOn_cap (S := fibre σ.M s) (by
      ext v
      change (_, _, s) ∈ σ.M ↔ _
      rw [hσM]
      rfl) 1 (one_pow 2)
    exact ⟨F, hF, isTypical_mono (F := .ofHeight F hF) hk hF'⟩

/-- There is a function `χ` such that the functions `t + c(s) χ t` on an interval are a simplex of
the bordisms with framed functions if and only if `c` is smooth. -/
theorem exists_interval_iff : ∃ χ : ℝ → ℝ, ∀ (l : ℕ) (c : ExtSimplex l → ℝ), (∀ s, |c s| ≤ 1) →
    ((∃ σ : FramedBordSimplex 0 1 0 {G | G.IsKTypical (-1)} (fun _ => 1) l,
      σ.toPBordSimplex = intervalBord l ∧
        ∀ s b, (σ.framedFunction s).toFun b = height b.1 + c s * χ (height b.1)) ↔
      ExtSimplex.IsSmooth c) := by
  obtain ⟨χ, h1, h2, h3, h4, -⟩ := exists_bump
  refine ⟨χ, fun l c hc => ⟨?_, fun h => ?_⟩⟩
  · rintro ⟨⟨σ, F, _, hF, hK⟩, rfl, h⟩
    exact (isFramedFamily_interval_iff h1 h3 h hK).1 hF
  · choose F hF hF' using fun s => exists_intervalFunction (l := l) h1 h2 h4 (hc s) s
    exact ⟨⟨_, F, fun s => isCut_interval h1 h2 h4 (hc s) (hF s),
      (isFramedFamily_interval_iff h1 h3 hF hF').2 h, hF'⟩, rfl, hF⟩

/-- An interval has several framed functions, so the forgetful functor is not injective on the
morphisms of the top dimension. -/
theorem not_injective_forget :
    ¬ Function.Injective (((BordFF.forget 0).app (op fun _ => ⦋1⦌)).app (op ⦋0⦌)) := by
  obtain ⟨χ, h1, h2, h3, h4, -⟩ := exists_bump
  have hc : |(0 : ℝ)| ≤ 1 := abs_zero.trans_le zero_le_one
  choose F hF _ using fun s => exists_intervalFunction (l := 0) h1 h2 h4 abs_one.le s
  choose G hG _ using fun s => exists_intervalFunction (l := 0) h1 h2 h4 hc s
  let σ (F : ∀ s, BordFramedFunction (intervalBord 0) s) (hF : ∀ s, IsCut _ s (F s).toFun) :
      ((FramedBordV 0 (0 + 1) 0 univ).obj (op fun _ => ⦋1⦌)).obj (op ⦋0⦌) :=
    ⟨_, F, hF, isFramedFamily_zero F, fun s => (F s).isOfClass_univ⟩
  let τ := σ F fun s => isCut_interval h1 h2 h4 abs_one.le (hF s)
  let τ' := σ G fun s => isCut_interval h1 h2 h4 hc (hG s)
  intro h
  have h5 : τ = τ' := stage_injective (h (PBord.ext
    ((forget_stage τ).1.trans (forget_stage τ').1.symm)
    ((forget_stage τ).2.trans (forget_stage τ').2.symm)))
  have h6 := (FramedBordSimplex.ext_frame_iff.1 h5).2.1 (ExtSimplex.vertex 0) 0
    (mem_fibre_intervalBord.2 (by simp)) (mem_fibre_intervalBord.2 (by simp))
  exact h3 (by simpa using (hF _ _).symm.trans (h6.trans (hG _ _)))

end

end Published5.BordFFSanity
