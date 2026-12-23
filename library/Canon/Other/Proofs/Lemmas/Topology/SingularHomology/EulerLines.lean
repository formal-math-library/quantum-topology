import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.EulerAttach
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.EulerCover
import Mathlib.Analysis.Convex.Contractible

/-!
# Euler characteristics of sets met by a family of lines

In a product neighbourhood `L × (-1, 1)` a set that meets each line upwards closed below a level
shrinks onto the part at or above that level, so both have one Euler characteristic; a set that
meets each line in a set star shaped about one level has that of `L`, and so has a product with an
interval.

## Main results

* `Canon.hasEulerChar_push_iff`
* `Canon.hasEulerChar_of_star`
* `Canon.HasEulerChar.image_prod`
-/

noncomputable section

open Set Function Topology
open scoped ContinuousMap unitInterval

namespace Canon

variable {T L : Type} [TopologicalSpace T] [TopologicalSpace L] {e : L × Ioo (-1 : ℝ) 1 → T}

/-- A set that meets each line upwards closed between two levels, and not below the lower one,
shrinks onto its part that is not below the upper one. -/
theorem nonempty_homotopyEquiv_push [T2Space T] [CompactSpace L] (he : IsOpenEmbedding e)
    {X : Set T} (a b : Ioo (-1 : ℝ) 1) (hlow : ∀ p, e p ∈ X → p.2 < a → b ≤ p.2)
    (hup : ∀ l s s', e (l, s) ∈ X → b ≤ s → s ≤ s' → s' ≤ a → e (l, s') ∈ X) :
    Nonempty (↥(X \ e '' {p | p.2 < a}) ≃ₕ ↥X) := by
  set low : Set X := Subtype.val ⁻¹' (e '' {p | p.2 < a}) with hlowdef
  have hlowo : IsOpen low := (he.isOpenMap _ ((isOpen_gt' a).preimage continuous_snd)).preimage
    continuous_subtype_val
  set K : Set (L × Ioo (-1 : ℝ) 1) := univ ×ˢ Icc b a with hK
  have hKc : IsCompact K := isCompact_univ.prod <| Subtype.isCompact_iff.2 <|
    (image_subtype_val_Icc b a :
      Subtype.val '' Icc b a = Icc b.1 a.1) ▸ isCompact_Icc
  set P : Set X := Subtype.val ⁻¹' (e '' K) with hP
  have hPc : IsClosed P := (hKc.image he.continuous).isClosed.preimage continuous_subtype_val
  have hcover : lowᶜ ∪ P = univ := eq_univ_of_forall fun x => by
    by_cases hx : x ∈ low
    · obtain ⟨p, hp, hpx⟩ := hx
      exact Or.inr ⟨p, ⟨mem_univ _, hlow p (hpx ▸ x.2) hp, hp.le⟩, hpx⟩
    · exact Or.inl hx
  rcases isEmpty_or_nonempty L with hL | hL
  · rw [eq_empty_of_isEmpty {p : L × Ioo (-1 : ℝ) 1 | p.2 < a}, image_empty, sdiff_empty]
    exact ⟨.refl _⟩
  have : Nonempty (L × Ioo (-1 : ℝ) 1) := ⟨(Classical.arbitrary L, a)⟩
  set inv := invFun e with hinv
  have hinv' : ∀ p, inv (e p) = p := leftInverse_invFun he.injective
  have hinvK : ∀ x : P, inv x.1.1 ∈ K ∧ e (inv x.1.1) = x.1.1 := fun x => by
    obtain ⟨p, hp, hpx⟩ := x.2
    rw [← hpx, hinv']
    exact ⟨hp, rfl⟩
  have hinvc : Continuous fun x : P => inv x.1.1 := by
    refine (he.isEmbedding.continuous_iff).2 ?_
    rw [show e ∘ (fun x : P => inv x.1.1) = fun x : P => x.1.1 from funext fun x => (hinvK x).2]
    exact continuous_subtype_val.comp continuous_subtype_val
  have hmem : ∀ (s : I) (x : P), (inv x.1.1).2.1 + s.1 * (a.1 - (inv x.1.1).2.1) ∈
      Icc (inv x.1.1).2.1 a.1 := fun s x => by
    have h := (hinvK x).1.2.2
    have h' : (inv x.1.1).2.1 ≤ a.1 := h
    constructor <;> nlinarith [s.2.1, s.2.2]
  let lev : I × P → Ioo (-1 : ℝ) 1 := fun q =>
    ⟨(inv q.2.1.1).2.1 + q.1.1 * (a.1 - (inv q.2.1.1).2.1),
      (inv q.2.1.1).2.2.1.trans_le (hmem q.1 q.2).1, (hmem q.1 q.2).2.trans_lt a.2.2⟩
  have hlevX : ∀ q : I × P, e ((inv q.2.1.1).1, lev q) ∈ X := fun q =>
    hup _ (inv q.2.1.1).2 _ ((hinvK q.2).2.symm ▸ q.2.1.2) (hinvK q.2).1.2.1 (hmem q.1 q.2).1
      (hmem q.1 q.2).2
  let G : C(I × P, P) := ⟨fun q => ⟨⟨e ((inv q.2.1.1).1, lev q), hlevX q⟩,
      ⟨_, ⟨mem_univ _, (hinvK q.2).1.2.1.trans (hmem q.1 q.2).1, (hmem q.1 q.2).2⟩, rfl⟩⟩, by
    have h1 : Continuous fun q : I × P => inv q.2.1.1 := hinvc.comp continuous_snd
    have h2 : Continuous lev := Continuous.subtype_mk
      (((continuous_subtype_val.comp h1.snd)).add
        ((continuous_subtype_val.comp continuous_fst).mul
          (continuous_const.sub (continuous_subtype_val.comp h1.snd)))) _
    exact ((he.continuous.comp (h1.fst.prodMk h2)).subtype_mk hlevX).subtype_mk _⟩
  have hGval : ∀ s x, (G (s, x)).1.1 = e ((inv x.1.1).1, lev (s, x)) := fun _ _ => rfl
  have hA : ∀ x : X, x ∈ lowᶜ ↔ x.1 ∈ X \ e '' {p | p.2 < a} := fun x =>
    ⟨fun h => ⟨x.2, h⟩, fun h => h.2⟩
  obtain ⟨E⟩ := exists_homotopyEquiv_of_part hlowo.isClosed_compl hPc hcover G
    (fun x => Subtype.ext (Subtype.ext (by
      rw [hGval, show lev (0, x) = (inv x.1.1).2 from Subtype.ext (by simp [lev])]
      exact (hinvK x).2)))
    (fun x => by
      show (G (1, x)).1.1 ∉ e '' {p | p.2 < a}
      rw [hGval, show lev (1, x) = a from Subtype.ext (by simp [lev])]
      rintro ⟨p, hp, he'⟩
      rw [he.injective he'] at hp
      exact lt_irrefl a hp)
    fun s x hx => Subtype.ext (Subtype.ext (by
      have ha : (inv x.1.1).2 = a := le_antisymm (hinvK x).1.2.2
        (not_lt.1 fun hlt => hx ⟨_, hlt, (hinvK x).2⟩)
      rw [hGval, show lev (s, x) = (inv x.1.1).2 from Subtype.ext (by simp [lev, ha])]
      exact (hinvK x).2))
  exact ⟨((subsetHomeomorph sdiff_subset).trans (Homeomorph.setCongr
    (Set.ext fun x => (hA x).symm))).toHomotopyEquiv.trans E⟩

/-- So the two have one Euler characteristic, if either has one. -/
theorem hasEulerChar_push_iff [T2Space T] [CompactSpace L] (he : IsOpenEmbedding e)
    {X : Set T} (a b : Ioo (-1 : ℝ) 1) (hlow : ∀ p, e p ∈ X → p.2 < a → b ≤ p.2)
    (hup : ∀ l s s', e (l, s) ∈ X → b ≤ s → s ≤ s' → s' ≤ a → e (l, s') ∈ X) {χ : ℤ} :
    HasEulerChar ↥(X \ e '' {p | p.2 < a}) χ ↔ HasEulerChar ↥X χ :=
  let ⟨E⟩ := nonempty_homotopyEquiv_push he a b hlow hup
  ⟨fun h => h.of_homotopyEquiv E, fun h => h.of_homotopyEquiv E.symm⟩

/-- A set of the neighbourhood that meets every line in a set star shaped about one level has the
Euler characteristic of the family of lines. -/
theorem hasEulerChar_of_star (he : IsEmbedding e) {F : Set (L × Ioo (-1 : ℝ) 1)}
    (a : Ioo (-1 : ℝ) 1) (ha : ∀ l, (l, a) ∈ F)
    (hstar : ∀ l s s', (l, s) ∈ F → s' ∈ uIcc s a → (l, s') ∈ F) {χ : ℤ}
    (hL : HasEulerChar L χ) : HasEulerChar ↥(e '' F) χ := by
  let A : Set (L × Ioo (-1 : ℝ) 1) := {p | p.2 = a}
  have hAF : A ⊆ F := fun p (hp : p.2 = a) => by
    rw [show p = (p.1, a) from Prod.ext rfl hp]
    exact ha _
  let E : A ≃ₜ L :=
    { toFun := fun p => p.1.1
      invFun := fun l => ⟨(l, a), rfl⟩
      left_inv := fun p => Subtype.ext (Prod.ext rfl (p.2 : p.1.2 = a).symm)
      right_inv := fun _ => rfl }
  have hmem : ∀ q : I × F, q.2.1.2.1 + q.1.1 * (a.1 - q.2.1.2.1) ∈ uIcc q.2.1.2.1 a.1 :=
    fun q => by
      rcases le_total q.2.1.2.1 a.1 with h | h
      · rw [uIcc_of_le h]
        constructor <;> nlinarith [q.1.2.1, q.1.2.2]
      · rw [uIcc_of_ge h]
        constructor <;> nlinarith [q.1.2.1, q.1.2.2]
  have hIoo : ∀ q : I × F, q.2.1.2.1 + q.1.1 * (a.1 - q.2.1.2.1) ∈ Ioo (-1 : ℝ) 1 := fun q =>
    (ordConnected_Ioo.uIcc_subset q.2.1.2.2 a.2) (hmem q)
  have hval : ∀ q : I × F, (⟨_, hIoo q⟩ : Ioo (-1 : ℝ) 1) ∈ uIcc q.2.1.2 a := fun q => by
    rcases le_total q.2.1.2 a with h | h
    · rw [uIcc_of_le h]
      exact (uIcc_of_le (show q.2.1.2.1 ≤ a.1 from h)).subset (hmem q)
    · rw [uIcc_of_ge h]
      exact (uIcc_of_ge (show a.1 ≤ q.2.1.2.1 from h)).subset (hmem q)
  obtain ⟨G⟩ := exists_homotopyEquiv_of_shrink hAF
    ⟨fun q : I × F => (⟨(q.2.1.1, ⟨_, hIoo q⟩),
      hstar _ q.2.1.2 _ q.2.2 (hval q)⟩ : F), by fun_prop⟩
    (fun p => Subtype.ext (Prod.ext rfl (Subtype.ext (by simp))))
    (fun p => show (⟨_, hIoo (1, p)⟩ : Ioo (-1 : ℝ) 1) = a from Subtype.ext (by simp))
    fun p (hp : p.1.2 = a) => Subtype.ext (Prod.ext rfl (Subtype.ext (by simp [hp])))
  exact ((hL.of_homeomorph E.symm).of_homotopyEquiv G).of_homeomorph (he.homeomorphImage F)

/-- A product with an interval of levels has the Euler characteristic of the other factor. -/
theorem HasEulerChar.image_prod (he : IsEmbedding e) {L' : Set L} {χ : ℤ}
    (h : HasEulerChar L' χ) {J : Set (Ioo (-1 : ℝ) 1)} (hJ : OrdConnected J) (hne : J.Nonempty) :
    HasEulerChar ↥(e '' L' ×ˢ J) χ := by
  obtain ⟨a, ha⟩ := hne
  have h' := hasEulerChar_of_star (e := fun p : L' × Ioo (-1 : ℝ) 1 => e (p.1.1, p.2))
    (he.comp (IsEmbedding.subtypeVal.prodMap IsEmbedding.id)) (F := {p | p.2 ∈ J}) a (fun _ => ha)
    (fun _ s s' (hs : s ∈ J) hs' => hJ.uIcc_subset hs ha hs') h
  rwa [show (fun p : L' × Ioo (-1 : ℝ) 1 => e (p.1.1, p.2)) '' {p | p.2 ∈ J} = e '' L' ×ˢ J from
    Set.ext fun x => ⟨by rintro ⟨p, hp, rfl⟩; exact ⟨(p.1.1, p.2), ⟨p.1.2, hp⟩, rfl⟩,
      by rintro ⟨p, hp, rfl⟩; exact ⟨(⟨p.1, hp.1⟩, p.2), hp.2, rfl⟩⟩] at h'

end Canon

end
