/-
Simple objects in a category where every morphism has a generalised inverse.
-/
import Canon.Other.Proofs.Lemmas.Category.IndFiniteSemisimple.Basic
import Mathlib.CategoryTheory.Idempotents.Basic
import Mathlib.CategoryTheory.Simple
import Mathlib.Order.Zorn

/-!
# Simple objects seen by a cocontinuous functor

Let every morphism of a cocomplete preadditive category `M` have a generalised inverse, and let
`F` be a functor out of `M`. If a compact object maps nonzero into a value of `F` and `F`
preserves coproducts, it maps nonzero into the value of a simple object. If `F` preserves filtered
colimits, such a simple object is compact.

* `BraidedDualizability.FFT.exists_simple_hom_ne_zero`: simple objects exist.
* `BraidedDualizability.FFT.isFinitelyPresentable_simple_of_hom_ne_zero`: they are compact.
-/

universe v u u'

namespace BraidedDualizability.FFT

open CategoryTheory Limits

variable {M : Type u} [Category.{v} M] [Preadditive M] {E : Type u'} [Category.{v} E]
  [Preadditive E]
  (hinv : ∀ {X Y : M} (f : X ⟶ Y), ∃ g, f ≫ g ≫ f = f) (F : M ⥤ E) [F.Additive]

include hinv

/-- An object in which all idempotents are trivial is simple. -/
theorem simple_of_idempotents {z : M} (hz : 𝟙 z ≠ 0)
    (h : ∀ q : z ⟶ z, q ≫ q = q → q = 0 ∨ q = 𝟙 z) : Simple z where
  mono_isIso_iff_nonzero {w} m hm := by
    refine ⟨fun _ hm0 => hz ?_, fun hm0 => ?_⟩
    · exact (IsIso.inv_hom_id m).symm.trans ((congrArg (inv m ≫ ·) hm0).trans comp_zero)
    · obtain ⟨g, hg⟩ := hinv m
      have hmg : m ≫ g = 𝟙 w := (cancel_mono m).1 (by simpa using hg)
      rcases h (g ≫ m) (by rw [Category.assoc, hg]) with hq | hq
      · exact absurd (by rw [← hg, hq, comp_zero]) hm0
      · exact ⟨g, hmg, hq⟩

/-- A nonzero morphism out of a simple object has a left inverse. -/
theorem exists_comp_eq_id_of_simple {s : M} [Simple s] [IsIdempotentComplete M] {y : M}
    (l : s ⟶ y) (hl : l ≠ 0) : ∃ g, l ≫ g = 𝟙 s := by
  obtain ⟨g, hg⟩ := hinv l
  obtain ⟨z, i, ρ, hiρ, hρi⟩ := IsIdempotentComplete.idempotents_split s (l ≫ g)
    (by rw [Category.assoc, reassoc_of% hg])
  have : Mono i := mono_of_mono_fac hiρ
  have hi : i ≠ 0 := fun hi => hl <| by
    rw [← hg, ← Category.assoc, ← hρi, hi, comp_zero, zero_comp]
  have := isIso_of_mono_of_nonzero hi
  have hρ : ρ = inv i := by rw [← cancel_epi i, hiρ, IsIso.hom_inv_id]
  exact ⟨g, by rw [← hρi, hρ, IsIso.inv_hom_id]⟩

variable [HasCoproducts.{v} M] [IsIdempotentComplete M]

/-- If a compact object maps nonzero into a value of a functor that preserves coproducts, it maps
nonzero into the value of a simple object. -/
theorem exists_simple_hom_ne_zero [HasCoproducts.{v} E] [HasFiniteCoproducts E]
    [HasFilteredColimitsOfSize.{v, v} E] [∀ J : Type v, PreservesColimitsOfShape (Discrete J) F]
    {t : E} [IsFinitelyPresentable.{v} t] {x : M} (h : t ⟶ F.obj x) (hh : h ≠ 0) :
    ∃ (s : M) (_ : Simple s) (h' : t ⟶ F.obj s), h' ≠ 0 := by
  classical
  let B := {e : x ⟶ x // e ≫ e = e ∧ h ≫ F.map e ≠ h}
  let r : B → B → Prop := fun a b => a.1 ≫ b.1 = a.1
  have hrtrans : ∀ {a b c : B}, r a b → r b c → r a c := fun {a b c} hab hbc => by
    have hab : a.1 ≫ b.1 = a.1 := hab
    have hbc : b.1 ≫ c.1 = b.1 := hbc
    change a.1 ≫ c.1 = a.1
    rw [← hab, Category.assoc, hbc]
  let z₀ : B := ⟨0, by simp, by simpa [F.map_zero] using hh.symm⟩
  have hub : ∀ c : Set B, IsChain r c → ∃ ub, ∀ a ∈ c, r a ub := fun c hc => by
    let ι : (∐ fun _ : c => x) ⟶ x := Sigma.desc fun i => i.1.1
    obtain ⟨g, hg⟩ := hinv ι
    have he : ∀ i : c, i.1.1 ≫ g ≫ ι = i.1.1 := fun i => by
      have hi : Sigma.ι (fun _ : c => x) i ≫ ι = i.1.1 := Sigma.ι_desc _ _
      rw [← hi, Category.assoc, hg]
    refine ⟨⟨g ≫ ι, by rw [Category.assoc, hg], fun hbad => ?_⟩, fun a ha => he ⟨a, ha⟩⟩
    let hF := isColimitCofanMkObjOfIsColimit F (fun _ : c => x) _
      (coproductIsCoproduct fun _ : c => x)
    obtain ⟨s, hs⟩ := Canon.exists_finset_eq_sum_cofanProj hF (h ≫ F.map g)
    have hfac : h = ∑ i ∈ s, (h ≫ F.map g ≫ Canon.cofanProj hF i) ≫ F.map i.1.1 := by
      conv_lhs => rw [← hbad, F.map_comp, ← Category.assoc]; erw [hs]
      erw [Preadditive.sum_comp]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hi : F.map (Sigma.ι (fun _ : c => x) i) ≫ F.map ι = F.map i.1.1 := by
        rw [← F.map_comp, Sigma.ι_desc]
      simp only [Category.assoc]
      exact congrArg (fun t => h ≫ F.map g ≫ Canon.cofanProj hF i ≫ t) hi
    have hdir : ∀ s : Finset c, ∃ b : B, (b = z₀ ∨ b ∈ c) ∧ ∀ i ∈ s, r i.1 b := fun s => by
      induction s using Finset.induction with
      | empty => exact ⟨z₀, Or.inl rfl, by simp⟩
      | @insert a s _ ih =>
        obtain ⟨b, hb, hbs⟩ := ih
        by_cases hab : r a.1 b
        · exact ⟨b, hb, fun i hi => (Finset.mem_insert.1 hi).elim (fun e => e ▸ hab) (hbs i)⟩
        have hba : r b a.1 := hb.elim (fun e => e ▸ (zero_comp : (0 : x ⟶ x) ≫ a.1.1 = 0))
          fun hb => (hc a.2 hb fun e => hab (e ▸ a.1.2.1)).resolve_left hab
        exact ⟨a.1, Or.inr a.2, fun i hi => (Finset.mem_insert.1 hi).elim
          (fun e => e ▸ a.1.2.1) fun hi => hrtrans (hbs i hi) hba⟩
    obtain ⟨b, -, hb⟩ := hdir s
    refine b.2.2 ?_
    exact (congrArg (· ≫ F.map b.1) hfac).trans ((Preadditive.sum_comp _ _ _).trans
      ((Finset.sum_congr rfl fun i hi => by
        rw [Category.assoc, ← F.map_comp, show i.1.1 ≫ b.1 = i.1.1 from hb i hi]).trans hfac.symm))
  obtain ⟨⟨e, he, hbad⟩, hmax⟩ := exists_maximal_of_chains_bounded hub hrtrans
  obtain ⟨z, i, ρ, hiρ, hρi⟩ := IsIdempotentComplete.idempotents_split x (𝟙 x - e)
    (by simp [Preadditive.sub_comp, Preadditive.comp_sub, he])
  have heρ : e ≫ ρ = 0 := by
    have h' : (e ≫ ρ) ≫ i = 0 := by simp [Category.assoc, hρi, Preadditive.comp_sub, he]
    simpa [hiρ] using h' =≫ ρ
  have hie : i ≫ e = 0 := by
    have h' : ρ ≫ i ≫ e = 0 := by
      rw [← Category.assoc, hρi, Preadditive.sub_comp, Category.id_comp, he, sub_self]
    simpa [reassoc_of% hiρ] using i ≫= h'
  have hz : h ≫ F.map ρ ≠ 0 := fun h0 => hbad <| by
    have h' := h0 =≫ F.map i
    rw [zero_comp, Category.assoc, ← F.map_comp, hρi, F.map_sub, F.map_id, Preadditive.comp_sub,
      Category.comp_id, sub_eq_zero] at h'
    exact h'.symm
  refine ⟨z, simple_of_idempotents hinv (fun h0 => hz ?_) fun q hq => ?_, _, hz⟩
  · rw [← Category.comp_id ρ, h0, comp_zero, F.map_zero, comp_zero]
  have key : ∀ p : z ⟶ z, p ≫ p = p → h ≫ F.map (e + ρ ≫ p ≫ i) ≠ h → p = 0 := fun p hp hb => by
    have h1 : e ≫ (e + ρ ≫ p ≫ i) = e := by simp [Preadditive.comp_add, he, reassoc_of% heρ]
    have h2 : (e + ρ ≫ p ≫ i) ≫ (e + ρ ≫ p ≫ i) = e + ρ ≫ p ≫ i := by
      simp [Preadditive.add_comp, Preadditive.comp_add, he, hie, reassoc_of% heρ,
        reassoc_of% hiρ, reassoc_of% hp]
    have h3 : (e + ρ ≫ p ≫ i) ≫ e = e + ρ ≫ p ≫ i := hmax ⟨_, h2, hb⟩ h1
    have h4 : ρ ≫ p ≫ i = 0 := by simpa [Preadditive.add_comp, he, hie] using h3.symm
    simpa [reassoc_of% hiρ, hiρ] using i ≫= h4 =≫ ρ
  rcases eq_or_ne (h ≫ F.map (e + ρ ≫ q ≫ i)) h with h1 | h1
  · refine Or.inr (sub_eq_zero.1 (key (𝟙 z - q) ?_ fun h2 => hbad ?_)).symm
    · simp [Preadditive.sub_comp, Preadditive.comp_sub, hq]
    · have h' : h ≫ F.map e + h ≫ F.map (ρ ≫ i) = h := by
        rw [← Preadditive.comp_add, ← F.map_add, hρi]
        simp
      have h3 : h ≫ F.map (e + ρ ≫ q ≫ i) + h ≫ F.map (e + ρ ≫ (𝟙 z - q) ≫ i) =
          h ≫ F.map e + (h ≫ F.map e + h ≫ F.map (ρ ≫ i)) := by
        simp only [F.map_add, Preadditive.comp_add, Preadditive.sub_comp, Preadditive.comp_sub,
          Category.id_comp, F.map_sub]
        abel
      rw [h1, h2, h'] at h3
      exact (add_right_cancel h3).symm
  · exact Or.inl (key q hq h1)

omit [HasCoproducts.{v} M] in
/-- A simple object is compact when a functor preserving filtered colimits receives a nonzero
morphism from a compact object at it. -/
theorem isFinitelyPresentable_simple_of_hom_ne_zero [PreservesFilteredColimitsOfSize.{v, v} F]
    {t : E} [IsFinitelyPresentable.{v} t] {s : M} [Simple s] (h : t ⟶ F.obj s) (hh : h ≠ 0) :
    IsFinitelyPresentable.{v} s := by
  have hmono : ∀ {y : M} (l : s ⟶ y), h ≫ F.map l = 0 → l = 0 := fun {y} l h0 => by
    by_contra hl
    obtain ⟨g, hg⟩ := exists_comp_eq_id_of_simple hinv l hl
    exact hh (by simpa [← F.map_comp, hg] using h0 =≫ F.map g)
  refine isFinitelyPresentable_iff_preservesFilteredColimits.2 ⟨fun J _ _ => ⟨fun {K} =>
    ⟨fun {c} hc => ⟨Types.FilteredColimit.isColimitOf' _ _ (fun (a : s ⟶ c.pt) => ?_)
      (fun j (a b : s ⟶ K.obj j) (hab : a ≫ c.ι.app j = b ≫ c.ι.app j) => ?_)⟩⟩⟩⟩
  · obtain ⟨j, u, hu⟩ := IsFinitelyPresentable.exists_hom_of_isColimit
      (isColimitOfPreserves F hc) (h ≫ F.map a)
    have hu : u ≫ F.map (c.ι.app j) = h ≫ F.map a := hu
    let ιj : K.obj j ⟶ c.pt := c.ι.app j
    have hu : u ≫ F.map ιj = h ≫ F.map a := hu
    obtain ⟨g, hg⟩ := hinv ιj
    have h0 : a ≫ (𝟙 c.pt - g ≫ ιj) = 0 := hmono _ <| by
      rw [F.map_comp, ← Category.assoc, ← hu, Category.assoc, ← F.map_comp,
        Preadditive.comp_sub, Category.comp_id, hg, sub_self, F.map_zero, comp_zero]
    rw [Preadditive.comp_sub, Category.comp_id, sub_eq_zero] at h0
    exact ⟨j, a ≫ g, h0.trans (Category.assoc _ _ _).symm⟩
  · obtain ⟨l, v, w, hvw⟩ := IsFinitelyPresentable.exists_eq_of_isColimit
      (isColimitOfPreserves F hc) (h ≫ F.map (a - b)) (0 : t ⟶ F.obj (K.obj j)) (by
        change (h ≫ F.map (a - b)) ≫ F.map (c.ι.app j) = 0 ≫ F.map (c.ι.app j)
        rw [Category.assoc, ← F.map_comp, Preadditive.sub_comp, hab, sub_self, F.map_zero,
          comp_zero, zero_comp])
    refine ⟨l, v, ?_⟩
    change a ≫ K.map v = b ≫ K.map v
    rw [← sub_eq_zero, ← Preadditive.sub_comp]
    refine hmono _ ?_
    rw [F.map_comp, ← Category.assoc]
    exact hvw.trans zero_comp

end BraidedDualizability.FFT
