import Canon.Other.Proofs.Lemmas.Skein.PantsSystem.Arcs
import Canon.Other.Proofs.Lemmas.Skein.PantsSystem.Dips
import Canon.Other.Proofs.Lemmas.Skein.PantsSystem.OncePairs
import Canon.Other.Proofs.Lemmas.Skein.PantsSystem.TwiceCurves

/-!
# The pants system of the standard surface less chosen points

For each hole the section above it and its rim meet once. The other loops are the bays round the
middle holes, each met twice by the section below its hole, and the cuts between the items, each
met twice by its dual. Values on the paths of the surface show that the loops and the partners of
the holes bound no disc and that the smoothings of each twice meeting pair differ.

## Main results

* `Canon.StandardSurface.exists_modelPants`
-/

noncomputable section

open Set Function TopologicalSpace
open scoped Manifold ContDiff
open Path.Homotopic (Quotient)

namespace Canon.StandardSurface

open HandlebodyProfile RegularFunction

variable {g p : ℕ}

/-- An arc whose ends are over no chosen abscissa avoids the chosen points. -/
theorem markPoint_notMem {h : ℝ × ℝ → ℝ} {O S : Set (ℝ × ℝ)} {e e' : ℝ × ℝ}
    (hS : IsSectionArc g h O S e e')
    (he : ∀ q, q = e ∨ q = e' → ∀ j : Fin p, q.1 ≠ markAbscissa g p j) (j : Fin p) :
    (markAbscissa g p j, rim g (markAbscissa g p j)) ∉ S := fun hj => by
  obtain ⟨h₁, h₂⟩ := markAbscissa_mem (g := g) j
  have h0 : planeProfile g (markAbscissa g p j, rim g (markAbscissa g p j)) = 0 := by
    refine profile_eq_zero (k := none) ?_
    have hR : 0 ≤ (3 * (g : ℝ) + 2) ^ 2 - markAbscissa g p j ^ 2 := by
      nlinarith [(g.cast_nonneg : (0 : ℝ) ≤ g)]
    simp [factor, rim, Real.sq_sqrt hR]
  exact he _ ((hS.zero_iff _).1 ⟨hj, h0⟩) j rfl

/-- The middle holes and the cuts which carry the loops of the system meeting their partners
twice. -/
def twiceIndex (g p : ℕ) : Finset (ℕ ⊕ ℕ) :=
  (Finset.Icc 1 (min (g - 1) (g + p - 2))).disjSum
    (Finset.Icc (if g = 0 then 2 else 1) (if p = 0 then g - 1 else g + p - 2))

/-- There are as many such loops as required. -/
theorem card_twiceIndex (h : 3 ≤ 2 * g + p) : (twiceIndex g p).card = 2 * g + p - 3 := by
  rw [twiceIndex, Finset.card_disjSum, Nat.card_Icc, Nat.card_Icc]
  split_ifs <;> omega

/-- The bounds on the indices. -/
theorem mem_twiceIndex {x : ℕ ⊕ ℕ} (hx : x ∈ twiceIndex g p) :
    (∀ i, x = .inl i → 1 ≤ i ∧ i < g ∧ i + 2 ≤ g + p) ∧
      ∀ k, x = .inr k → 1 ≤ k ∧ k < g + p ∧ (k = 1 → 0 < g) ∧ (k + 1 = g + p → p = 0) := by
  rcases x with i | k
  · refine ⟨fun _ e => ?_, fun _ e => nomatch e⟩
    obtain rfl := Sum.inl.inj e
    simp only [twiceIndex, Finset.inl_mem_disjSum, Finset.mem_Icc] at hx
    omega
  · refine ⟨fun _ e => (nomatch e), fun _ e => ?_⟩
    obtain rfl := Sum.inr.inj e
    simp only [twiceIndex, Finset.inr_mem_disjSum, Finset.mem_Icc] at hx
    split_ifs at hx <;> omega

/-- What the plane arcs of a loop and of its partner are, by kind. -/
private def IsKind (g p : ℕ) : ℕ ⊕ ℕ → Set (ℝ × ℝ) → Set (ℝ × ℝ) → Prop
  | .inl i, S, T => T = holeSection g i false ∧ S = bay g i ∧
      ∀ q ∈ S, ∀ l : ℕ, l < g → q.1 = 3 * ((l : ℝ) + 1) → q.2 < 0
  | .inr k, S, T => S = cutSection g p k ∧ (∀ l, l ≠ k → Disjoint (cutSection g p l) T) ∧
      (∀ l, l < g → Disjoint (holeSection g l true) T) ∧
      ∀ i, i < g → 1 ≤ i → i + 1 < g + p → Disjoint (bay g i) T

/-- The pair of curves of one index with its values. -/
private theorem exists_twicePair {x : ℕ ⊕ ℕ} (hx : x ∈ twiceIndex g p) {U : Opens (Surface g)}
    (hU : (U : Set (Surface g)) = (range fun j => rimPoint g true (markAbscissa g p j))ᶜ) :
    ∃ (S T : Set (ℝ × ℝ)) (γ δ : SimpleClosedCurve (𝓡 2) (Surface g)) (hγ : γ.range ⊆ U)
      (hδ : δ.range ⊆ U), IsKind g p x S T ∧ γ.range = plane ⁻¹' S ∧ δ.range = plane ⁻¹' T ∧
      (∀ q ∈ S, planeProfile g q = 0 → factor g none !₂[q.1, q.2, 0] = 0) ∧
      γ.IsTransverse δ ∧
      ∃ s₀ s₁ t₀ t₁ : ℝ, s₁ ∈ Ioo s₀ (s₀ + 1) ∧ t₁ ∈ Ioo t₀ (t₀ + 1) ∧
        γ s₀ = δ t₀ ∧ γ s₁ = δ t₁ ∧ γ.range ∩ δ.range = {γ s₀, γ s₁} ∧
        (γ.IsPositiveSide (StandardCollar.orientation g) Skein.Torus.planeOrientation s₀
            (δ.velocity t₀) ↔
          ¬γ.IsPositiveSide (StandardCollar.orientation g) Skein.Torus.planeOrientation s₁
            (δ.velocity t₁)) ∧
        ∃ Ψ : ∀ a b : U, Quotient a b → Equiv.Perm (Fin 5), IsPathValue Ψ ∧
          curveValue Ψ (γ.curveIn U hγ) s₀ (s₀ + 1) ≠ 1 ∧
          let A₁ := curveValue Ψ (γ.curveIn U hγ) s₀ s₁
          let A₂ := curveValue Ψ (γ.curveIn U hγ) s₁ (s₀ + 1)
          let B₁ := curveValue Ψ (δ.curveIn U hδ) t₀ t₁
          let B₂ := curveValue Ψ (δ.curveIn U hδ) t₁ (t₀ + 1)
          let w := B₂ * A₂⁻¹ * B₁⁻¹ * A₁
          let w' := B₁⁻¹ * A₂⁻¹ * B₂ * A₁
          w ≠ 1 ∧ w' ≠ 1 ∧ ¬IsConj w w' ∧ ¬IsConj w w'⁻¹ := by
  have hlift : ∀ {V : Set (ℝ × ℝ)} {γ : SimpleClosedCurve (𝓡 2) (Surface g)}
      (hγ : γ.range ⊆ U), γ.range = plane ⁻¹' V →
      (∀ q ∈ V, ∀ l : ℕ, l < g → q.1 = 3 * ((l : ℝ) + 1) → q.2 < 0) →
      ∀ (t : ℝ) (l : Fin g), (plane (γ.curveIn U hγ t : Surface g)).1 = 3 * (((l : ℕ) : ℝ) + 1) →
        (plane (γ.curveIn U hγ t : Surface g)).2 < 0 := fun hγ he hV t l hl =>
    hV _ (he.le ⟨t, rfl⟩) l l.2 hl
  rcases x with i | k
  · obtain ⟨hi, hig, hin⟩ := (mem_twiceIndex hx).1 i rfl
    obtain ⟨O, e, e', hS, hSy, he, he', q, hpos, hq, hind⟩ := exists_bay (g := g) hig
    have hSstrip := fun q (hq : q ∈ bay g i) => abs_sub_lt_of_mem_bay hq
    have hT := isSectionArc_holeSection (g := g) hig false
    have hg : (i : ℝ) + 1 ≤ g := by exact_mod_cast hig
    have hmark : ∀ (j : Fin p) (x : ℝ), |x - 3 * ((i : ℝ) + 1)| < 3 / 2 →
        markAbscissa g p j ≠ x := fun j x hx he => by
      linarith [(abs_lt.1 hx).2, (markAbscissa_mem (g := g) j).1]
    obtain ⟨γ, δ, hγ, hδ, hγr, hδr, htr, s₀, s₁, t₀, t₁, hs, ht, h₀, h₁, hinter, hsign, h₁', hfg,
      hf'g⟩ := exists_curves_of_arcs hU hS hT hq hpos
        hind
        (fun j hj => hmark j _ ((hSstrip _ hj).trans (by norm_num)) rfl)
        (fun j hj => hmark j _
          (by rw [show markAbscissa g p j = 3 * ((i : ℝ) + 1) from hj.1]; norm_num) rfl)
    have hTy : ∀ q ∈ holeSection g i false, q.2 < 0 := fun q hq => by
      simpa [sign] using hq.2.2
    have hTend := fun q h => ((hT.zero_iff q).2 h)
    obtain ⟨Ψ, hΨ, hs1, hw⟩ := exists_values_bay hU hi hig hin h₁'
      (hlift hγ hγr hSy)
      (hlift hδ hδr fun q hq l _ _ => hTy q hq) hfg
      (d := (3 * ((i : ℝ) + 1), -1)) (d' := (3 * ((i : ℝ) + 1), -rim g (3 * ((i : ℝ) + 1))))
      (by
        obtain ⟨u, u', hu, hu', hor, hz⟩ := hf'g
        exact ⟨u, u', hu, hu', by simpa using hor.symm, hz⟩)
      ⟨he.1, he.2.1, he.2.2, (hSstrip e ((hS.zero_iff e).2 (.inl rfl)).1).trans (by norm_num)⟩
      ⟨he'.1, he'.2.1, he'.2.2,
        (hSstrip e' ((hS.zero_iff e').2 (.inr rfl)).1).trans (by norm_num)⟩
      (by simp [factor])
      ⟨by
        have hR : 0 ≤ (3 * (g : ℝ) + 2) ^ 2 - (3 * ((i : ℝ) + 1)) ^ 2 := by
          nlinarith [(i.cast_nonneg : (0 : ℝ) ≤ i)]
        simp [factor, rim, Real.sq_sqrt hR],
        (hTy _ (hT.zero_iff _ |>.2 (.inl (by simp))).1)⟩
    refine ⟨_, _, γ, δ, hγ, hδ, ⟨rfl, rfl, hSy⟩, hγr, hδr, fun q hqS h0 => ?_, htr, s₀, s₁, t₀, t₁,
      hs, ht, h₀, h₁, hinter, hsign, Ψ, hΨ, hs1, hw⟩
    rcases (hS.zero_iff q).1 ⟨hqS, h0⟩ with rfl | rfl
    exacts [he.1, he'.1]
  · obtain ⟨hk, hkn, hkg, hkp⟩ := (mem_twiceIndex hx).2 k rfl
    obtain ⟨h, O, T, d, d', hT, hTy, hTcut, hTup, hTbay, hTm, ⟨q, hpos, hq, hind⟩, hd, hd'⟩ :=
      exists_cutDual (g := g) (p := p) hk hkn hkg hkp
    have hS := isSectionArc_cutSection (g := g) (p := p) hkn.le
    obtain ⟨γ, δ, hγ, hδ, hγr, hδr, htr, s₀, s₁, t₀, t₁, hs, ht, h₀, h₁, hinter, hsign, h₁', hfg,
      hf'g⟩ := exists_curves_of_arcs hU hS hT hq hpos
        hind
        (fun j hj => markAbscissa_ne_cutAbscissa j k hj.1) (markPoint_notMem hT hTm)
    set c := cutAbscissa g p k
    obtain ⟨hc0, hc1⟩ := cutAbscissa_mem (g := g) (p := p) hkn.le
    have hR : 0 < (3 * (g : ℝ) + 2) ^ 2 - c ^ 2 := by nlinarith
    have hrim : 0 < rim g c := Real.sqrt_pos.2 hR
    have hfac : ∀ y : ℝ, y ^ 2 = rim g c ^ 2 → factor g none !₂[c, y, 0] = 0 := fun y hy => by
      simp [factor, hy, rim, Real.sq_sqrt hR.le]
    obtain ⟨Ψ, hΨ, hs1, hw⟩ := exists_values_cut hU hk hkn h₁'
      (hlift hγ hγr fun q hq l hl he => by
        have h32 := le_abs_cutAbscissa_sub (g := g) (p := p) k hl
        rw [← hq.1, he, sub_self, abs_zero] at h32
        norm_num at h32)
      (hlift hδ hδr hTy)
      (e := (c, rim g c)) (e' := (c, -rim g c))
      (by
        obtain ⟨u, u', hu, hu', hor, hz⟩ := hfg
        exact ⟨u, u', hu, hu', hor.symm, hz⟩)
      hf'g ⟨hfac _ rfl, hrim, itemsBelow_cutAbscissa hkn.le⟩
      ⟨hfac _ (neg_sq _), neg_neg_of_pos hrim⟩ hd hd'
    refine ⟨_, T, γ, δ, hγ, hδ, ⟨rfl, hTcut, hTup, hTbay⟩, hγr, hδr, fun q hqS h0 => ?_, htr,
      s₀, s₁,
      t₀, t₁, hs, ht, h₀, h₁, hinter, hsign, Ψ, hΨ, hs1, hw⟩
    rcases (hS.zero_iff q).1 ⟨hqS, h0⟩ with rfl | rfl
    exacts [hfac _ (neg_sq _), hfac _ rfl]

/-- **The pants system of the model.** On the standard surface less the chosen points there are
disjoint loops, one through each hole met once by a partner and the others met twice, with
values on paths showing that they bound no disc and that the smoothings differ. -/
theorem exists_modelPants (h : 3 ≤ 2 * g + p) {U : Opens (Surface g)}
    (hU : (U : Set (Surface g)) = (range fun j => rimPoint g true (markAbscissa g p j))ᶜ) :
    ∃ (c d : Fin g ⊕ Fin (2 * g + p - 3) → SimpleClosedCurve (𝓡 2) (Surface g))
      (hcU : ∀ i, (c i).range ⊆ U) (hdU : ∀ i, (d i).range ⊆ U),
      (Pairwise fun i j => Disjoint (c i).range (c j).range) ∧
      (∀ i j, i ≠ j → Disjoint (c i).range (d j).range) ∧
      (∀ i, (c (.inl i)).IsTransverse (d (.inl i)) ∧
        ((c (.inl i)).range ∩ (d (.inl i)).range).ncard = 1) ∧
      (∀ i, ∃ Ψ : ∀ a b : U, Quotient a b → Equiv.Perm (Fin 5), IsPathValue Ψ ∧
        ∃ s, curveValue Ψ ((c i).curveIn U (hcU i)) s (s + 1) ≠ 1) ∧
      (∀ i, ∃ Ψ : ∀ a b : U, Quotient a b → Equiv.Perm (Fin 5), IsPathValue Ψ ∧
        ∃ s, curveValue Ψ ((d (.inl i)).curveIn U (hdU _)) s (s + 1) ≠ 1) ∧
      ∀ i, (c (.inr i)).IsTransverse (d (.inr i)) ∧
        ∃ s₀ s₁ t₀ t₁ : ℝ, s₁ ∈ Ioo s₀ (s₀ + 1) ∧ t₁ ∈ Ioo t₀ (t₀ + 1) ∧
          c (.inr i) s₀ = d (.inr i) t₀ ∧ c (.inr i) s₁ = d (.inr i) t₁ ∧
          (c (.inr i)).range ∩ (d (.inr i)).range = {c (.inr i) s₀, c (.inr i) s₁} ∧
          ((c (.inr i)).IsPositiveSide (StandardCollar.orientation g)
              Skein.Torus.planeOrientation s₀ ((d (.inr i)).velocity t₀) ↔
            ¬(c (.inr i)).IsPositiveSide (StandardCollar.orientation g)
              Skein.Torus.planeOrientation s₁ ((d (.inr i)).velocity t₁)) ∧
          ∃ Ψ : ∀ a b : U, Quotient a b → Equiv.Perm (Fin 5), IsPathValue Ψ ∧
            let A₁ := curveValue Ψ ((c (.inr i)).curveIn U (hcU _)) s₀ s₁
            let A₂ := curveValue Ψ ((c (.inr i)).curveIn U (hcU _)) s₁ (s₀ + 1)
            let B₁ := curveValue Ψ ((d (.inr i)).curveIn U (hdU _)) t₀ t₁
            let B₂ := curveValue Ψ ((d (.inr i)).curveIn U (hdU _)) t₁ (t₀ + 1)
            let w := B₂ * A₂⁻¹ * B₁⁻¹ * A₁
            let w' := B₁⁻¹ * A₂⁻¹ * B₂ * A₁
            w ≠ 1 ∧ w' ≠ 1 ∧ ¬IsConj w w' ∧ ¬IsConj w w'⁻¹ := by
  classical
  obtain ⟨en⟩ : Nonempty (Fin (2 * g + p - 3) ≃ ↥(twiceIndex g p)) :=
    ⟨((Finset.equivFin _).trans (finCongr (card_twiceIndex h))).symm⟩
  choose a b ha hb har hbr hbt hbn hav hbv using fun i : Fin g => exists_oncePair i hU
  choose S T γ δ hγ hδ hkind hγr hδr houter htr s₀ s₁ t₀ t₁ hs ht h₀ h₁ hinter hsign Ψ hΨ hs1 hw
    using fun i => exists_twicePair (en i).2 hU
  have hne : ∀ i j, i ≠ j → ((en i : ↥(twiceIndex g p)) : ℕ ⊕ ℕ) ≠ en j := fun i j hij e =>
    hij (en.injective (Subtype.ext e))
  -- upper sections against the arcs of the other pairs
  have hupS : ∀ (l : Fin g) i, Disjoint (holeSection g l true) (S i) := by
    intro l i
    have hk := hkind i
    rcases hx : ((en i : ↥(twiceIndex g p)) : ℕ ⊕ ℕ) with m | m <;> rw [hx] at hk
    · obtain ⟨-, hS, hy⟩ := hk
      exact disjoint_holeSection_of_strip
        (fun q hq => abs_sub_lt_of_mem_bay (hS ▸ hq)) hy l.2 (by simp)
    · rw [hk.1]
      exact (disjoint_cutSection_holeSection m l.2 true).symm
  have hupT : ∀ (l : Fin g) i, Disjoint (holeSection g l true) (T i) := by
    intro l i
    have hk := hkind i
    rcases hx : ((en i : ↥(twiceIndex g p)) : ℕ ⊕ ℕ) with m | m <;> rw [hx] at hk
    · rw [hk.1]
      exact disjoint_holeSection (by simp)
    · exact hk.2.2.1 l l.2
  have hSS : ∀ i j, i ≠ j → Disjoint (S i) (S j) := by
    intro i j hij
    have hki := hkind i
    have hkj := hkind j
    have hb := mem_twiceIndex (en i).2
    have hb' := mem_twiceIndex (en j).2
    rcases hx : ((en i : ↥(twiceIndex g p)) : ℕ ⊕ ℕ) with m | m <;>
      rcases hy : ((en j : ↥(twiceIndex g p)) : ℕ ⊕ ℕ) with m' | m' <;>
      rw [hx] at hki hb <;> rw [hy] at hkj hb'
    · rw [hki.2.1, hkj.2.1]
      exact disjoint_of_strip (fun e => hne i j hij (by rw [hx, hy, e]))
        (fun q => abs_sub_lt_of_mem_bay) fun q => abs_sub_lt_of_mem_bay
    · rw [hki.2.1, hkj.1]
      exact (disjoint_cutSection_of_strip (hb.1 m rfl).2.1
        (fun q => abs_sub_lt_of_mem_bay) m').symm
    · rw [hki.1, hkj.2.1]
      exact disjoint_cutSection_of_strip (hb'.1 m' rfl).2.1 (fun q => abs_sub_lt_of_mem_bay) m
    · rw [hki.1, hkj.1]
      exact disjoint_cutSection fun e => hne i j hij (by rw [hx, hy, e])
  have hST : ∀ i j, i ≠ j → Disjoint (S i) (T j) := by
    intro i j hij
    have hki := hkind i
    have hkj := hkind j
    have hb := mem_twiceIndex (en i).2
    have hb' := mem_twiceIndex (en j).2
    rcases hx : ((en i : ↥(twiceIndex g p)) : ℕ ⊕ ℕ) with m | m <;>
      rcases hy : ((en j : ↥(twiceIndex g p)) : ℕ ⊕ ℕ) with m' | m' <;>
      rw [hx] at hki hb <;> rw [hy] at hkj hb'
    · rw [hkj.1]
      exact (disjoint_holeSection_of_strip
        (fun q hq => abs_sub_lt_of_mem_bay (hki.2.1 ▸ hq)) hki.2.2 (hb'.1 m' rfl).2.1
        fun e => hne i j hij
          (by rw [hx, hy]; exact congrArg Sum.inl (congrArg Prod.fst e).symm)).symm
    · rw [hki.2.1]
      obtain ⟨h1, h2, h3⟩ := hb.1 m rfl
      exact hkj.2.2.2 m h2 h1 (by omega)
    · rw [hki.1, hkj.1]
      exact disjoint_cutSection_holeSection m (hb'.1 m' rfl).2.1 false
    · rw [hki.1]
      exact hkj.2.1 m fun e => hne i j hij (by rw [hx, hy, e])
  refine ⟨Sum.elim b γ, Sum.elim a δ, fun i => ?_, fun i => ?_, ?_, ?_,
    fun i => ⟨hbt i, hbn i⟩, fun i => ?_, fun i => hav i, fun i => ⟨htr i, s₀ i, s₁ i, t₀ i, t₁ i,
      hs i, ht i, h₀ i, h₁ i, hinter i, hsign i, Ψ i, hΨ i, hw i⟩⟩
  · rcases i with i | i
    exacts [hb i, hγ i]
  · rcases i with i | i
    exacts [ha i, hδ i]
  · rintro (i | i) (j | j) hij <;> simp only [Sum.elim_inl, Sum.elim_inr, hbr, hγr]
    · exact (disjoint_holeSection fun e => hij (congrArg Sum.inl
        (Fin.ext (congrArg Prod.fst e)))).preimage _
    · exact (hupS i j).preimage _
    · exact (hupS j i).symm.preimage _
    · exact (hSS i j fun e => hij (congrArg Sum.inr e)).preimage _
  · rintro (i | i) (j | j) hij <;> simp only [Sum.elim_inl, Sum.elim_inr, hbr, har, hγr, hδr]
    · refine disjoint_left.2 fun x hx hx' => hij (congrArg Sum.inl ?_)
      have h1 : incl x 0 = 3 * (((i : ℕ) : ℝ) + 1) := hx.1
      have h2 := hx'.2
      simp only [factor, h1] at h2
      exact hole_eq_of_abs_sub_le (by
        rw [abs_le_one_iff_mul_self_le_one]; nlinarith [sq_nonneg (incl x 1)]) |>.symm
    · exact (hupT i j).preimage _
    · refine disjoint_left.2 fun x hx hx' => ?_
      have h0 : profile g (incl x) = 0 := by rw [← sq_height, hx'.1]; simp
      have hp : planeProfile g (plane x) = 0 :=
        (profile_congr (by simp [plane]) (by simp [plane])).trans h0
      have h1 := houter i _ hx hp
      rw [← factor_incl_eq_plane] at h1
      exact (factor_pos_of_nonpos h1.le (l := some j) (by simp)).ne' hx'.2
    · exact (hST i j fun e => hij (congrArg Sum.inr e)).preimage _
  · rcases i with i | i
    · exact hbv i
    · exact ⟨Ψ i, hΨ i, s₀ i, hs1 i⟩

end Canon.StandardSurface

end
