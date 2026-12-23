import Canon.Other.Proofs.Lemmas.Knot.Tangle.WordClosureIsotopy
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.SigmaInvariance
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Slide.BraidForm
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Slide.BraidedSlide
import Canon.Other.Proofs.Lemmas.QuantumInvariant.BraidBeads.Value
import Canon.Other.Proofs.Lemmas.QuantumInvariant.Modular.FramingChange
import Canon.Other.Proofs.Lemmas.QuantumInvariant.Modular.LinkValue
import Canon.Other.Proofs.Lemmas.QuantumInvariant.Modular.SlideDiagram
import Canon.Other.Proofs.QuantumInvariant.StateSum.FusionCategory

/-!
# The Reshetikhin–Turaev formula at a slide on a closed braid

A slide at a positive crossing of a closed braid is drawn by the closed cable with a letter left
out and one positive curl on the merged component. The slide identity for these diagrams makes
the weighted sums, and so the numbers of the formula, those of the closed braid.

## Main results

* `Canon.colouringSum_eq_of_slide`
* `Canon.Modular.linkValue_eq_of_slide`
* `Canon.Modular.linkValue_eq_of_isBandSlide`
-/

noncomputable section

open CategoryTheory MonoidalCategory

namespace Canon

open SlicedTangle BraidGroup BraidWord CableFormula BraidBeads

universe w v u

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Abelian C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [BraidedCategory C] [RibbonCategory C] [∀ s : SimpleClass C, HasScalarEnd_o k s.rep]
  [Fintype (SimpleClass C)] [IsFusionCategory k C]

/-- The weighted sum of a numbered diagram of a labelled closure with other framings is that of
the closed word with the twist scalars to the changes of the framing numbers. -/
theorem colouringSum_eq_sum_closedWord {n : ℕ} {w : BraidWord (n + 1)} {F : SpatialFramedLink}
    {f : Fin (n + 1) → Fin F.numComponents} (hf : IsLabelledClosure (ofWord w) F f)
    {φ : Fin F.numComponents → ℝ → EuclideanSpace ℝ (Fin 3)}
    {hφ : ∀ i, IsFraming (F.curve i) (φ i)}
    {d : SlicedTangle (Fin F.numComponents) (NoCoupon (Fin F.numComponents)) [] []}
    (hd : IsNumberedDiagram (F := ⟨F.toLink, φ, hφ⟩) d) (hd' : d.IsComponentLabelled)
    (hc : topColours (f ∘ Fin.rev) (w.map (Prod.map Fin.rev _root_.id) : BraidWord (n + 1)) =
      f ∘ Fin.rev) :
    colouringSum k C d hd' = ∑ ψ : Fin F.numComponents → SimpleClass C,
      (∏ i, qdim k (ψ i).rep) *
        (∏ i, twistScalar k (ψ i).rep ^ ((⟨F.toLink, φ, hφ⟩ : SpatialFramedLink).framingNumber i -
          F.framingNumber i)) *
        endScalar k (X := 𝟙_ C) ((closeUp (cutClosure (Coupon := NoCoupon (Fin F.numComponents))
          (f ∘ Fin.rev) (w.map (Prod.map Fin.rev _root_.id)) hc)).eval (fun i => (ψ i).rep)
          (noCouponMap fun i => (ψ i).rep)) := by
  obtain ⟨w', hw', hc', hdw'⟩ := hf.exists_isNumberedDiagram
  rw [colouringSum_eq_sum_of_framings (M := F.toLink) (φ := F.framing) (hφ := F.isFraming)
    hdw' hd hd']
  refine Finset.sum_congr (Finset.ext fun _ => by simp) fun ψ _ => congrArg₂ (· * ·) rfl ?_
  obtain ⟨h₁, h₂, he⟩ := BraidWord.wordIsotopic_closeUp (f ∘ Fin.rev) hw' hc' hc
  exact congrArg (fun g : 𝟙_ C ⟶ 𝟙_ C => endScalar k g)
    (eval_eq_of_equivalent (respectsCouponMoves_noCoupon _) he)

/-- A labelling that is constant along the strands of a labelled closure factors through the
components. -/
theorem exists_comp_eq_of_topColours {n : ℕ} {W : BraidWord (n + 1)} {F : SpatialFramedLink}
    {g : Fin (n + 1) → Fin F.numComponents} (hg : IsLabelledClosure (ofWord W) F g) {κ : Type*}
    (c : Fin (n + 1) → κ)
    (hc : topColours (c ∘ Fin.rev) (W.map (Prod.map Fin.rev _root_.id) : BraidWord (n + 1)) =
      c ∘ Fin.rev) :
    ∃ σ : Fin F.numComponents → κ, ∀ P, σ (g P) = c P := by
  have hstep : ∀ q, c (toPerm (ofWord W) q) = c q := fun q => by
    have h := congrFun hc q.rev
    rw [topColours_map_rev] at h
    simpa using h
  have hcyc : ∀ a b, (toPerm (ofWord W)).SameCycle a b → c a = c b := by
    intro a b hab
    obtain ⟨z, rfl⟩ := hab.exists_nat_pow_eq
    clear hab
    induction z with
    | zero => rfl
    | succ z ih => rw [pow_succ', Equiv.Perm.mul_apply, hstep, ih]
  exact ⟨fun l => c (hg.surjective l).choose, fun P =>
    hcyc _ _ ((hg.apply_eq_iff _ _).1 (hg.surjective (g P)).choose_spec)⟩

/-- **The slide at a crossing of a closed braid keeps the weighted sum.** -/
theorem colouringSum_eq_of_slide {M L : SpatialFramedLink} {i j : Fin M.numComponents}
    (hij : i ≠ j) {n : ℕ} {u w : BraidWord (n + 1)} {e : Fin (n + 1 - 1)}
    {f : Fin (n + 1) → Fin M.numComponents}
    (hf : IsLabelledClosure (ofWord (u ++ (e, true) :: w : BraidWord (n + 1))) M f)
    (hlow : f (toPerm (ofWord u) (left e)) = j) (hup : f (toPerm (ofWord u) (right e)) = i)
    {s : Fin (n + 1) → ℕ} (hs : ∀ p, s p = if f p = j then 2 else 1)
    {N d : ℕ} (hN : ∑ p, s p = N + 1) (hd : d = 0 ∨ d = 1)
    {g : Fin (N + 1) → Fin L.numComponents}
    (hg : IsLabelledClosure (ofWord (toWord (N + 1) (blockLetters u s ++
      ((blockGrid (s ∘ toPerm (ofWord u)) (e, true)).eraseIdx d ++
        blockLetters w (s ∘ toPerm (ofWord u) ∘ Equiv.swap (left e) (right e)))))) L g)
    {φ : Fin L.numComponents → ℝ → EuclideanSpace ℝ (Fin 3)}
    {hφ : ∀ l, IsFraming (L.curve l) (φ l)}
    (hfr : ∀ l, (⟨L.toLink, φ, hφ⟩ : SpatialFramedLink).framingNumber l = L.framingNumber l +
      if g (topName (blockStart s (toPerm (ofWord u) (right e)))) = l then 1 else 0)
    (hcard : L.numComponents = M.numComponents)
    {dM : SlicedTangle (Fin M.numComponents) (NoCoupon (Fin M.numComponents)) [] []}
    (hM : dM.IsNumberedDiagram) (hM' : dM.IsComponentLabelled)
    {dL : SlicedTangle (Fin L.numComponents) (NoCoupon (Fin L.numComponents)) [] []}
    (hL : IsNumberedDiagram (F := ⟨L.toLink, φ, hφ⟩) dL) (hL' : dL.IsComponentLabelled) :
    colouringSum k C dM hM' = colouringSum k C dL hL' := by
  classical
  set p₀ := toPerm (ofWord u) (right e)
  -- the labels of the cable
  have hblk : ∀ P : Fin (N + 1), ∃ x : Fin (n + 1) × ℕ,
      x.2 < s x.1 ∧ blockStart s x.1 + x.2 = (P : ℕ) := fun P => by
    obtain ⟨p, l, hl, h⟩ := exists_blockStart_add s (Fin.cast hN.symm P)
    exact ⟨(p, l), hl, h⟩
  choose x hx hxP using hblk
  have huniq : ∀ {p q : Fin (n + 1)} {a b : ℕ}, a < s p → b < s q →
      blockStart s p + a = blockStart s q + b → p = q ∧ a = b := fun {p q a b} ha hb h => by
    rcases lt_trichotomy p q with hlt | rfl | hlt
    · have := blockStart_add_le s hlt; omega
    · exact ⟨rfl, by omega⟩
    · have := blockStart_add_le s hlt; omega
  let c : Fin (N + 1) → Fin M.numComponents := fun P =>
    if f (x P).1 = j ∧ (x P).2 + d = 1 then i else f (x P).1
  have hcP : ∀ (P : Fin (N + 1)) p l, l < s p → (P : ℕ) = blockStart s p + l →
      c P = if f p = j ∧ l + d = 1 then i else f p := fun P p l hl h => by
    obtain ⟨rfl, rfl⟩ := huniq (hx P) hl ((hxP P).trans h)
    rfl
  have := RibbonCategory.isSpherical (C := C)
  have := isFiniteSemisimpleSpherical_of_isFusionCategory (k := k) (C := C)
  obtain ⟨hW, key⟩ := BraidLine.sum_qdim_mul_eval_slide (isCompleteSimpleFamily_rep (C := C) k)
    (θ := fun t => twistScalar k t.rep) (fun t => twist_eq_smul t.rep) f u w e hij
    (fun ψ => ∏ l ∈ Finset.univ.erase j, qdim k (ψ l).rep)
    (fun ψ t => Finset.prod_congr rfl fun l hl => by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hl)])
    hf.topColours_rev
    (fun p q hp hq => (hf.apply_eq_iff p q).1 (hp.trans hq.symm)) hlow hup s hs hN hd c hcP
  have hmul : ∀ ψ : Fin M.numComponents → SimpleClass C,
      qdim k (ψ j).rep * ∏ l ∈ Finset.univ.erase j, qdim k (ψ l).rep = ∏ l, qdim k (ψ l).rep :=
    fun ψ => Finset.mul_prod_erase _ (fun l => qdim k (ψ l).rep) (Finset.mem_univ j)
  simp only [hmul] at key
  obtain ⟨σ, hσ⟩ := exists_comp_eq_of_topColours hg c hW
  have hpos : ∀ p, 0 < s p := fun p => by rw [hs]; split <;> omega
  have hplace : ∀ p l, l < s p → ∃ P : Fin (N + 1), (P : ℕ) = blockStart s p + l := fun p l hl =>
    ⟨⟨blockStart s p + l, by have := add_le_sum s p; omega⟩, rfl⟩
  have hsurj : Function.Surjective σ := fun l => by
    obtain ⟨p, rfl⟩ := hf.surjective l
    have hl : (if f p = j then 1 - (1 - d) else 0) < s p := by
      rw [hs]; split <;> omega
    obtain ⟨P, hP⟩ := hplace p _ hl
    refine ⟨g P, (hσ P).trans ((hcP P p _ hl hP).trans (if_neg fun h => ?_))⟩
    rw [if_pos h.1] at h
    omega
  let E : Fin L.numComponents ≃ Fin M.numComponents := Equiv.ofBijective σ
    ((Fintype.bijective_iff_surjective_and_card σ).2 ⟨hsurj, by simp [hcard]⟩)
  have hj : f p₀ ≠ j := hup.trans_ne hij
  have htop : E (g (topName (blockStart s p₀))) = i := by
    refine (hσ _).trans ((hcP _ p₀ 0 (hpos p₀) ?_).trans ?_)
    · have := add_le_sum s p₀
      have := hpos p₀
      simp only [topName, Fin.val_ofNat, add_zero]
      exact Nat.mod_eq_of_lt (by omega)
    · rw [if_neg fun h => hj h.1]; exact hup
  -- the two sums
  rw [colouringSum_eq_sum_closedWord hf (φ := M.framing) (hφ := M.isFraming) hM hM'
      hf.topColours_rev,
    colouringSum_eq_sum_closedWord hg hL hL' hg.topColours_rev]
  simp only [sub_self, zpow_zero, Finset.prod_const_one, mul_one]
  rw [key, ← (E.arrowCongr (Equiv.refl (SimpleClass C))).symm.sum_comp]
  refine Finset.sum_congr rfl fun ψ _ => ?_
  have hE : ∀ l, ((E.arrowCongr (Equiv.refl (SimpleClass C))).symm ψ) l = ψ (E l) := fun l => rfl
  simp only [hE]
  refine congrArg₂ (· * ·) (congrArg₂ (· * ·) ?_ ?_) ?_
  · exact (E.prod_comp fun l => qdim k (ψ l).rep).symm
  · simp only [hfr, add_sub_cancel_left]
    rw [Finset.prod_eq_single (g (topName (blockStart s p₀)))
      (fun l _ hl => by rw [if_neg hl.symm, zpow_zero]) (fun h => absurd (Finset.mem_univ _) h),
      if_pos rfl, zpow_one]
    exact congrArg (fun z => twistScalar k (ψ z).rep) htop.symm
  · refine congrArg (fun z : 𝟙_ C ⟶ 𝟙_ C => endScalar k z) ?_
    have hσ' : (⇑E) ∘ (g ∘ Fin.rev) = c ∘ Fin.rev := funext fun P => hσ P.rev
    have hW' := hW
    rw [← hσ'] at hW'
    have hcol := BraidWord.colourStrands_closeUp_cutClosure
      (Coupon := NoCoupon (Fin M.numComponents)) (g := ⇑E) (g ∘ Fin.rev) _ hg.topColours_rev hW'
    have hev := SlicedTangle.eval_colourStrands (⇑E) (fun l => (ψ l).rep)
      (closeUp (cutClosure (Coupon := NoCoupon (Fin L.numComponents)) (g ∘ Fin.rev) _
        hg.topColours_rev))
    rw [hcol] at hev
    refine Eq.trans ?_ hev
    clear hcol hev
    revert hW'
    rw [hσ']
    intro _
    rfl

namespace Modular

omit [Fintype (SimpleClass C)]

variable [Finite (SimpleClass C)]

/-- **The number of a link at a band slide drawn on a closed braid.** If `A` is isotopic to the
closed braid `M`, a band slide takes `A` to `B`, and `B` is isotopic to the cable of `M` that
draws the slide, then `A` and `B` have one number. -/
theorem linkValue_eq_of_slide (D : k) {A B M L : SpatialFramedLink} (hAB : A.IsBandSlide B)
    (hAM : A.IsIsotopicUnoriented M) {i j : Fin M.numComponents} (hij : i ≠ j)
    {n : ℕ} {u w : BraidWord (n + 1)} {e : Fin (n + 1 - 1)}
    {f : Fin (n + 1) → Fin M.numComponents}
    (hf : IsLabelledClosure (ofWord (u ++ (e, true) :: w : BraidWord (n + 1))) M f)
    (hlow : f (toPerm (ofWord u) (left e)) = j) (hup : f (toPerm (ofWord u) (right e)) = i)
    {s : Fin (n + 1) → ℕ} (hs : ∀ p, s p = if f p = j then 2 else 1)
    {N d : ℕ} (hN : ∑ p, s p = N + 1) (hd : d = 0 ∨ d = 1)
    {g : Fin (N + 1) → Fin L.numComponents}
    (hg : IsLabelledClosure (ofWord (toWord (N + 1) (blockLetters u s ++
      ((blockGrid (s ∘ toPerm (ofWord u)) (e, true)).eraseIdx d ++
        blockLetters w (s ∘ toPerm (ofWord u) ∘ Equiv.swap (left e) (right e)))))) L g)
    {φ : Fin L.numComponents → ℝ → EuclideanSpace ℝ (Fin 3)}
    {hφ : ∀ l, IsFraming (L.curve l) (φ l)}
    (hfr : ∀ l, (⟨L.toLink, φ, hφ⟩ : SpatialFramedLink).framingNumber l = L.framingNumber l +
      if g (topName (blockStart s (toPerm (ofWord u) (right e)))) = l then 1 else 0)
    (hB : (⟨L.toLink, φ, hφ⟩ : SpatialFramedLink).IsIsotopicUnoriented B) :
    linkValue k C D A = linkValue k C D B := by
  cases nonempty_fintype (SimpleClass C)
  have hcard : L.numComponents = M.numComponents := by
    obtain ⟨e₀, -⟩ := hAB
    obtain ⟨_, e₁, -⟩ := hAM
    obtain ⟨_, e₂, -⟩ := hB
    exact Fin.equiv_iff_eq.1 ⟨e₂.trans (e₀.symm.trans e₁)⟩
  obtain ⟨dM, hM⟩ := M.exists_isNumberedDiagram
  obtain ⟨dL, hL⟩ := (⟨L.toLink, φ, hφ⟩ : SpatialFramedLink).exists_isNumberedDiagram
  rw [linkValue_congr D hAM, ← linkValue_congr D hB,
    linkValue_eq D hM.isComponentLabelled hM.representsFramed,
    linkValue_eq D hL.isComponentLabelled hL.representsFramed, reshetikhinTuraevFormula,
    reshetikhinTuraevFormula, ← hB.sigma_eq.1, ← hB.sigma_eq.2, hAB.sigma_eq.1, hAB.sigma_eq.2,
    hAM.sigma_eq.1, hAM.sigma_eq.2]
  refine congrArg₂ (· * ·)
    (congrArg₂ (· * ·) (by rw [show L.numComponents = M.numComponents from hcard]) rfl) ?_
  convert colouringSum_eq_of_slide (k := k) (C := C) hij hf hlow hup hs hN hd hg hfr hcard hM
    hM.isComponentLabelled hL hL.isComponentLabelled

/-- **A band slide keeps the number of a link.** -/
theorem linkValue_eq_of_isBandSlide (D : k) {A B : SpatialFramedLink} (h : A.IsBandSlide B) :
    linkValue k C D A = linkValue k C D B := by
  obtain ⟨M, i, j, p, ρ, hAM, hb, hg, hbb, ⟨hs⟩, hM⟩ := h.exists_braided_site
  obtain ⟨n, u, w, e, f, s, N, d, L, g, φ, hφ, hf, hlow, hup, hsz, hN, hd, hL, hfr, hB⟩ :=
    hs.exists_word_of_isSlideAt hb hg hbb hM
  exact linkValue_eq_of_slide D h hAM hs.ne hf hlow hup hsz hN hd hL hfr hB

end Modular

end Canon
